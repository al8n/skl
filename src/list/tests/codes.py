#!/usr/bin/env python3
"""Writes codes.txt: strange keys, and the code of each relative to every other one.

It says what a code is a second time, as plainly as it can, so that the table can hold the list to
it. Run it from any directory after a change here.
"""

import os

WIDTH, MOST, TOP = 3, 255, 0xFFFFFF

# A key is written as parts with `+` between them: bytes in hex, or `hh*n` for n equal bytes. `-` is
# the empty key.
KEYS = """
- 00 0000 000000 00000000 00*9 00*765 00*766 00*768 00*765+01 000001 0001 00ff 01 0100 010000 010001
61 6100 610000 61000000 6161 616161 61616100 61616161 6162 616200 61620000 616263 61626364 616264
75*3+30*12 75*3+30*11+31 75*3+30*10+31+30 75*3+30*9+313233 75*3+30*9+313234
78*762 78*764 78*765 78*765+00 78*765+0001 78*766 78*765+7900 78*768 78*771 78*764+79
ff ff00 ffff ffff00 ffffff ffffff00 ffffff01 ffffffff ffffff*1 ff*12 ff*765 ff*766 feffff
""".split()


def read(text):
    if text == "-":
        return b""
    key = b""
    for part in text.split("+"):
        byte, _, times = part.partition("*")
        key += bytes.fromhex(byte) * int(times or 1)
    return key


def column(key, i):
    """Column i of a key that goes on with zeros for ever."""
    return int.from_bytes((key[WIDTH * i : WIDTH * i + WIDTH] + bytes(WIDTH))[:WIDTH], "big")


def code(key, base, down):
    """The code of a key relative to one that stands before it."""
    for i in range(MOST):
        k, b = column(key, i), column(base, i)
        if down:
            k, b = TOP - k, TOP - b
        if k != b:
            assert k > b, "the base stands before the key"
            return i << 24 | (TOP - k)
    return MOST << 24


def main():
    keys = {}
    for text in KEYS:
        keys.setdefault(read(text), text)
    keys = sorted(keys.items())
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "codes.txt")
    with open(path, "w", encoding="ascii") as out:
        out.write("# Written by codes.py. A key, the codes of all keys behind it relative to it if the\n")
        out.write("# smallest stands first, and those of all keys before it if the largest does.\n")
        for i, (key, text) in enumerate(keys):
            up = [f"{code(other, key, False):x}" for other, _ in keys[i + 1 :]]
            down = [f"{code(other, key, True):x}" for other, _ in keys[:i]]
            out.write(f"{text}|{' '.join(up)}|{' '.join(down)}\n")


if __name__ == "__main__":
    main()
