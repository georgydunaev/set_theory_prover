"""Integration check for publication from registration alone; uses a scratch export."""
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def main():
    source = (ROOT / "program/mktd1/site/MKTD1_html_generator.ML").read_text()
    source = source.replace('use "mktd1/main/newchecker.ML";', 'use "mktd1/main/newchecker.ML";\nuse "../tests/sml_slices/symbol_reference_fixture.ML";', 1)
    with tempfile.TemporaryDirectory() as tmp:
        # [WHY] The pages of a system are published beside generated/, at the site root (tools/publish_pages.py).
        generated = Path(tmp) / "generated"
        generated.mkdir()
        script = Path(tmp) / "fixture.ML"
        script.write_text(source)
        env = dict(os.environ, OBELISK_GEN_DIR=str(generated))
        subprocess.run(["poly", "-q", "--error-exit", "--maxheap", "2300", "--use", str(script)],
                       cwd=ROOT / "program", stdin=subprocess.DEVNULL, env=env, check=True)
        for stem, label in [("constant", "FixtureZero"), ("function", "FixtureFunction"),
                            ("predicate", "FixturePredicate"), ("binder", "FixtureBinder")]:
            name = f"def_fixture_{stem}.html"
            source = (Path(tmp) / "MKTD1/definitions" / name).read_text()
            assert f'href="{name}" class="sym-link">{label}</a>' in source, name
        assert not (Path(tmp) / "MKTD1/definitions/def_fixture_alternate.html").exists()


if __name__ == "__main__":
    main()
