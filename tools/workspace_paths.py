"""The clones beside this repository: the site and foundations.

[WHY] In a worktree (.claude/worktrees/NAME) the parent folder is not the workspace; the main
checkout, named by git's common directory, has the other clones beside it (#8493).
"""
import os
import subprocess

REPO_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def workspace_dir():
    common = subprocess.run(["git", "-C", REPO_DIR, "rev-parse", "--path-format=absolute", "--git-common-dir"],
                            capture_output=True, text=True).stdout.strip()
    return os.path.dirname(os.path.dirname(common)) if common else os.path.dirname(REPO_DIR)


def sibling(name):
    """The path of the clone `name` beside this repository."""
    return os.path.join(workspace_dir(), name)
