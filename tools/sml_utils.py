"""Encode data passed to generated Standard ML scripts."""
import re


def sml_text(escaped: str) -> str:
    """What String.toString wrote in one line, as text."""
    plain = re.sub(rb"\\(\d{3}|.)", lambda m: bytes([int(m.group(1))]) if m.group(1).isdigit()
                   else {b"n": b"\n", b"t": b"\t"}.get(m.group(1), m.group(1)), escaped.encode("utf-8"))
    return plain.decode("utf-8", "replace")


def sml_string(value: str) -> str:
    """Encode a UTF-8 string using SML's three-digit decimal byte escapes."""
    return '"' + ''.join(
        chr(byte) if 32 <= byte < 127 and byte not in (34, 92)
        else "\\" + str(byte).zfill(3)
        for byte in value.encode("utf-8")
    ) + '"'
