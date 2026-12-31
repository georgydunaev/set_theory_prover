"""The clones beside this repository: the site and foundations.

[WHY] In a worktree (.claude/worktrees/NAME) the parent folder is not the workspace; the main
checkout, named by git's common directory, has the other clones beside it (#8493).

    python3 tools/workspace_paths.py     # print the folder that holds testing/, for the scripts of the detached runs
"""
import os
import subprocess

REPO_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def workspace_dir():
    common = subprocess.run(["git", "-C", REPO_DIR, "rev-parse", "--path-format=absolute", "--git-common-dir"],
                            capture_output=True, text=True).stdout.strip()
    return os.path.dirname(os.path.dirname(common)) if common else os.path.dirname(REPO_DIR)


def run_workspace(operators="/botworkspace"):
    """The folder that holds testing/, the folder of the detached runs: OBELISK_WS, or the operator's folder, or the one
    beside this repository.

    [WHY] In the cloud the runs are beside the repository, where tools/full_run_cloud.sh starts them, and a command by hand
    has to find them without OBELISK_WS. The operator's folder counts only with the repository in it: in the cloud
    tools/install_cakeml.sh makes one that holds only CakeML."""
    if os.environ.get("OBELISK_WS"):
        return os.environ["OBELISK_WS"]
    if os.path.exists(os.path.join(operators, "set_theory_prover", ".git")):
        return operators
    return workspace_dir()


def sibling(name):
    """The path of the clone `name` beside this repository."""
    return os.path.join(workspace_dir(), name)


if __name__ == "__main__":
    print(run_workspace())
