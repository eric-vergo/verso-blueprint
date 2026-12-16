#!/usr/bin/env python3
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
"""Promote a checked html-multi directory without replacing a preview."""

import argparse
from contextlib import contextmanager
import ctypes
import os
from pathlib import Path
import sys

SITE = "html-multi"


@contextmanager
def directory(path, base=None):
    """Open each component without following links and retain the final descriptor."""
    flags = os.O_DIRECTORY | os.O_NOFOLLOW | os.O_RDONLY
    fd = os.open(".", flags, dir_fd=base)
    try:
        for name in path.parts:
            child = os.open(name, flags, dir_fd=fd)
            os.close(fd)
            fd = child
        yield fd
    finally:
        os.close(fd)


def identity(*descriptors):
    """Identify the three directories, independently of their contents."""
    stats = map(os.fstat, descriptors)
    return ":".join(f"{s.st_dev}-{s.st_ino}" for s in stats)


def promote(stage, parent):
    """Rename between open directories with an atomic destination exclusion."""
    libc = ctypes.CDLL(None, use_errno=True)
    try:
        if sys.platform == "darwin":
            rename, exclusive = libc.renameatx_np, 0x4  # RENAME_EXCL
        elif sys.platform == "linux":
            rename, exclusive = libc.renameat2, 1  # RENAME_NOREPLACE
        else:
            raise SystemExit("Publication requires macOS or Linux")
    except AttributeError:
        raise SystemExit("Exclusive directory rename unavailable") from None
    if rename(stage, os.fsencode(SITE), parent, os.fsencode(SITE), exclusive):
        error = ctypes.get_errno()
        raise OSError(error, os.strerror(error), SITE)


def main():
    """Print identities before checks or require them again at promotion."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path, help="private directory containing html-multi")
    parser.add_argument("destination", type=Path, help="sibling html-multi path")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--identify", action="store_true", help="print directory identities")
    mode.add_argument("--expect", help="promote only with these directory identities")
    args = parser.parse_args()
    stage, destination = args.stage, args.destination
    if (stage.name in ("", SITE) or ".." in stage.parts
            or destination != stage.parent / SITE):
        parser.error("expected a private stage and its sibling html-multi")
    with (directory(stage.parent) as parent,
          directory(Path(stage.name), parent) as private,
          directory(Path(SITE), private) as site):
        token = identity(parent, private, site)
        if args.identify:
            print(token)
        elif token != args.expect:
            sys.exit("Publication directories changed")
        else:
            promote(private, parent)


if __name__ == "__main__":
    try:
        main()
    except OSError as error:
        sys.exit(f"Cannot promote site: {error}")
