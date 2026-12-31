"""Programs of theory files that `./obelisk compile` and `./obelisk run` have made, kept in build/obt_programs/ so that the same work is not
done twice: the extracted text, and the executable that a compiler made of it.

Each is stored under a hash of all that decides it (the caller gives it), so a change finds nothing old, and nobody has to look after it.
The type checker still judges the file each time. A stored file begins with its own hash, so a damaged one is thrown away.
`./obelisk compile --fresh FILE.obt -o PROGRAM` uses nothing that is kept: for a program that is given to others.
[WHY] They stay on the machine, unlike the verdicts: whoever starts such a program runs what is in it (decision systems/signed-verdicts).
"""
import contextlib
import hashlib
import os
import secrets

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
STORE = os.path.join(REPO, "build", "obt_programs")
KEPT = 40    # files; an extracted text has up to 1 MB, an executable up to 20 MB


def key(*parts):
    digest = hashlib.sha256()
    for part in parts:
        data = part if isinstance(part, bytes) else part.encode()
        digest.update(len(data).to_bytes(8, "big") + data)
    return digest.hexdigest()


def read(name):
    """The bytes that are kept under this key, or None."""
    path = os.path.join(STORE, name)
    try:
        with open(path, "rb") as f:
            checksum, data = f.read(65), f.read()
        os.utime(path)
    except OSError:
        return None
    if checksum != hashlib.sha256(data).hexdigest().encode() + b"\n":
        with contextlib.suppress(OSError):
            os.unlink(path)
        return None
    return data


def write(name, data):
    """Keeps the bytes, and removes the files that were not used for the longest time. A full disk is no reason to fail."""
    part = os.path.join(STORE, f"{name}.{secrets.token_hex(8)}")
    try:
        os.makedirs(STORE, exist_ok=True)
        with open(part, "wb") as f:
            f.write(hashlib.sha256(data).hexdigest().encode() + b"\n" + data)
        os.replace(part, os.path.join(STORE, name))
        times = {}
        for other in os.listdir(STORE):
            with contextlib.suppress(OSError):
                times[os.path.join(STORE, other)] = os.path.getmtime(os.path.join(STORE, other))
        for old in sorted(times, key=times.get)[:-KEPT]:
            with contextlib.suppress(OSError):
                os.unlink(old)
    except OSError:
        with contextlib.suppress(OSError):
            os.unlink(part)


def executable(name, destination, make):
    """Puts the executable that is kept under this key at `destination`; if there is none, `make` writes it there, and it is kept.
    name: None if nothing is to be kept or taken over."""
    data = read(name) if name else None
    if data is None:
        make()
        if name:
            with open(destination, "rb") as f:
                write(name, f.read())
        return
    part = f"{destination}.{secrets.token_hex(8)}"
    try:
        with open(part, "wb") as f:
            f.write(data)
        os.chmod(part, 0o777 & ~umask())
        os.replace(part, destination)
    except OSError:
        with contextlib.suppress(OSError):
            os.unlink(part)
        raise


def umask():
    now = os.umask(0o077)
    os.umask(now)
    return now
