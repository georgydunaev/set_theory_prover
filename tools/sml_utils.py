"""Encode data passed to generated Standard ML scripts."""


def sml_string(value: str) -> str:
    """Encode a UTF-8 string using SML's three-digit decimal byte escapes."""
    return '"' + ''.join(
        chr(byte) if 32 <= byte < 127 and byte not in (34, 92)
        else "\\" + str(byte).zfill(3)
        for byte in value.encode("utf-8")
    ) + '"'
