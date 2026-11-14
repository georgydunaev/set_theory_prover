#!/usr/bin/env python3
"""
Obelisk CLI REPL with Readline History & Non-Interactive Batch Mode (TKT-022)
=============================================================================
Provides an interactive and batch-friendly wrapper around the Obelisk NBG/MK
verifier and Poly/ML kernel:
  - Loads and saves command history to ~/.obelisk_history via Python's
    readline module when running interactively (sys.stdin.isatty()).
  - Automatically switches to quiet batch mode when stdin is not a TTY
    (or when --batch is passed), suppressing prompt banners and enforcing
    a strict per-batch execution timeout.
  - Handles SIGINT (Ctrl-C) cleanly and ensures any spawned `poly` child
    processes are terminated without leaving orphan/zombie processes.
"""

import argparse
import os
import readline
import signal
import subprocess
import sys
from pathlib import Path
from typing import List, Optional

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_HISTORY_PATH = Path(
    os.environ.get("OBELISK_HISTORY_FILE", str(Path.home() / ".obelisk_history"))
)
DEFAULT_TIMEOUT_SEC = float(os.environ.get("OBELISK_REPL_TIMEOUT", "30.0"))


class ObeliskReplRunner:
    """Manages Obelisk REPL evaluation, history persistence, and child process cleanup."""

    def __init__(
        self,
        history_path: Path = DEFAULT_HISTORY_PATH,
        timeout_sec: float = DEFAULT_TIMEOUT_SEC,
        interactive: Optional[bool] = None,
    ) -> None:
        self.history_path = Path(history_path)
        self.timeout_sec = timeout_sec
        self.interactive = sys.stdin.isatty() if interactive is None else interactive
        self._active_proc: Optional[subprocess.Popen] = None

    def load_history(self) -> None:
        """Load readline history from disk if available."""
        try:
            readline.clear_history()
            if self.history_path.exists():
                readline.read_history_file(str(self.history_path))
        except Exception:
            pass

    def save_history(self) -> None:
        """Persist readline history to disk."""
        try:
            self.history_path.parent.mkdir(parents=True, exist_ok=True)
            readline.set_history_length(1000)
            readline.write_history_file(str(self.history_path))
        except Exception:
            pass

    def record_history_entry(self, line: str) -> None:
        """Add a non-empty command line to readline history."""
        stripped = line.strip()
        if stripped:
            try:
                readline.add_history(stripped)
            except Exception:
                pass

    def cleanup_active_process(self) -> None:
        """Terminate and reap any active poly child process so no zombies remain."""
        proc = self._active_proc
        if proc is None:
            return
        try:
            if proc.poll() is None:
                try:
                    os.killpg(os.getpgid(proc.pid), signal.SIGKILL)
                except Exception:
                    proc.kill()
                proc.wait(timeout=2.0)
        except Exception:
            pass
        finally:
            for stream in (proc.stdin, proc.stdout, proc.stderr):
                if stream is not None:
                    try:
                        stream.close()
                    except Exception:
                        pass
            self._active_proc = None

    def evaluate_snippet(self, snippet: str, stage: str = "nbg") -> tuple[int, str, str]:
        """Evaluate an Obelisk surface declaration or SML expression with a strict timeout."""
        text = snippet.strip()
        if not text:
            return 0, "", ""

        if text in (":q", ":quit", ":exit"):
            return 0, "BYE", ""
        if text == ":help":
            help_msg = (
                "Obelisk Kernel CLI REPL (MKTD1-system & MKTD2-system):\n"
                "  formula <Name> = <Prop>;         Check MKTD2-theory formula well-formedness (Type)\n"
                "  theorem <Name> : <Prop> := <Pf>; Verify MKTD2-system constructive proof term\n"
                "  :sml <expr>                      Evaluate SML expression in Poly/ML (MKTD1-system & MKTD2-system)\n"
                "  :quit / :exit                    Exit the REPL\n"
            )
            return 0, help_msg, ""

        if text.startswith(":sml "):
            sml_expr = text[len(":sml ") :].strip()
            sml_payload = (
                f'PolyML.use "{REPO_ROOT / "program" / "all_obelisk_modules.ML"}";\n'
                f"{sml_expr};\n"
            )
            return self._run_poly(sml_payload)

        # Default: run through NBGSurfaceCompiler via Poly/ML
        stage_ctor = (
            "NBGTheoryStage.MK_Impredicative"
            if stage.lower() == "mk"
            else "NBGTheoryStage.NBG_Predicative"
        )
        escaped = (
            text.replace("\\", "\\\\")
            .replace('"', '\\"')
            .replace("\n", "\\n")
            .replace("\r", "")
        )
        sml_payload = (
            f'PolyML.use "{REPO_ROOT / "program" / "all_obelisk_modules.ML"}";\n'
            f'val _ = case NBGSurfaceCompiler.compileStringWithStage {stage_ctor} "{escaped}" of\n'
            f'   NBGSurfaceCompiler.CompileOK msg => print ("REPL_OK: " ^ msg ^ "\\n")\n'
            f'  | NBGSurfaceCompiler.CompileError err => (print ("REPL_ERR: " ^ err ^ "\\n"); OS.Process.exit OS.Process.failure);\n'
        )
        return self._run_poly(sml_payload)

    def _run_poly(self, sml_payload: str) -> tuple[int, str, str]:
        proc = subprocess.Popen(
            ["poly", "-q"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            cwd=str(REPO_ROOT / "program"),
            start_new_session=True,
        )
        self._active_proc = proc
        try:
            stdout, stderr = proc.communicate(input=sml_payload, timeout=self.timeout_sec)
            return proc.returncode, stdout, stderr
        except subprocess.TimeoutExpired:
            self.cleanup_active_process()
            return 124, "", f"TIMEOUT: Evaluation exceeded {self.timeout_sec}s limit.\n"
        finally:
            self.cleanup_active_process()

    def run_batch(self, stream_text: str, stage: str = "nbg") -> int:
        """Execute batch commands from non-TTY stdin without printing interactive prompts."""
        lines: List[str] = []
        for raw_line in stream_text.splitlines():
            stripped = raw_line.strip()
            if not stripped or stripped.startswith("#"):
                continue
            if stripped in (":q", ":quit", ":exit"):
                break
            lines.append(stripped)

        if not lines:
            return 0

        # If every line is a meta command, run line-by-line; otherwise batch surface code
        if all(l.startswith(":") for l in lines):
            rc = 0
            for cmd in lines:
                code, out, err = self.evaluate_snippet(cmd, stage=stage)
                if out:
                    sys.stdout.write(out)
                if err:
                    sys.stderr.write(err)
                if code != 0:
                    rc = code
                    break
            return rc

        combined = "\n".join(lines)
        code, out, err = self.evaluate_snippet(combined, stage=stage)
        if out:
            sys.stdout.write(out)
        if err:
            sys.stderr.write(err)
        return code

    def run_interactive(self, stage: str = "nbg") -> int:
        """Run interactive readline loop, saving history to ~/.obelisk_history on exit."""
        self.load_history()
        sys.stdout.write("Obelisk Interactive REPL (type :help for commands, :quit to exit)\n")
        sys.stdout.flush()
        try:
            while True:
                try:
                    line = input("obelisk> ")
                except EOFError:
                    sys.stdout.write("\n")
                    break
                except KeyboardInterrupt:
                    self.cleanup_active_process()
                    sys.stdout.write("\nInterrupted.\n")
                    break

                stripped = line.strip()
                if not stripped:
                    continue
                self.record_history_entry(stripped)
                if stripped in (":q", ":quit", ":exit"):
                    break

                code, out, err = self.evaluate_snippet(stripped, stage=stage)
                if out:
                    sys.stdout.write(out)
                if err:
                    sys.stderr.write(err)
        finally:
            self.cleanup_active_process()
            self.save_history()
        return 0


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Obelisk CLI REPL & Batch Verifier (TKT-022)")
    parser.add_argument(
        "--batch",
        action="store_true",
        help="Force non-interactive batch mode (suppress prompts)",
    )
    parser.add_argument(
        "--stage",
        choices=["nbg", "mk"],
        default="nbg",
        help="Verification theory stage (default: nbg)",
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=DEFAULT_TIMEOUT_SEC,
        help="Per-evaluation timeout in seconds (default: 30.0)",
    )
    parser.add_argument(
        "--history-file",
        type=Path,
        default=DEFAULT_HISTORY_PATH,
        help="Path to readline history file (default: ~/.obelisk_history)",
    )
    args = parser.parse_args(argv)

    is_interactive = False if args.batch else sys.stdin.isatty()
    runner = ObeliskReplRunner(
        history_path=args.history_file,
        timeout_sec=args.timeout,
        interactive=is_interactive,
    )

    def _sigint_handler(signum, frame):
        runner.cleanup_active_process()
        runner.save_history()
        sys.exit(130)

    signal.signal(signal.SIGINT, _sigint_handler)

    if not is_interactive:
        payload = sys.stdin.read()
        return runner.run_batch(payload, stage=args.stage)

    return runner.run_interactive(stage=args.stage)


if __name__ == "__main__":
    sys.exit(main())
