#!/usr/bin/env python3
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
"""Check a completed build against trusted inputs from outside the site."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def unique(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), "duplicate JSON key")
    return result


def digest(data):
    return hashlib.sha256(data).hexdigest()


def names(values):
    require(type(values) is list and all(type(x) is str and x for x in values)
            and len(values) == len(set(values)), "invalid or duplicate names")
    return set(values)


def check(args):
    site = args.site.resolve(strict=True)

    def read(path):
        file = site / path
        require(file.resolve(strict=True) == file and file.is_file(), f"invalid path {path}")
        return file.read_bytes()

    data = read("replay-evidence.json")
    require(digest(data) == args.sha256, "evidence digest mismatch")
    obj = json.loads(data, object_pairs_hook=unique)
    require(type(obj["schema"]) is int and obj["schema"] == 1, "unsupported schema")
    require(re.fullmatch("[a-f0-9]{32,64}", args.build) and obj["build"] == args.build,
            "wrong build")
    require(type(obj["reproducible"]) is bool and obj["recorded"] is False,
            "expected a fresh replay")
    require(obj["sources"] == "as-built" and obj["outcome"] == "accepted",
            "need current sources and accepted replay")
    for field in ["exportBytes", "records", "constants"]:
        require(type(obj[field]) is int and obj[field] > 0, f"invalid {field}")
    require(re.fullmatch("[a-f0-9]{64}", obj["exportKey"]), "invalid export key")
    require(args.con_leche != args.con_ron and len(obj["checkers"]) == 2,
            "need two distinct programs")
    for run, (name, sha) in zip(obj["checkers"], [("con-leche", args.con_leche),
                                                 ("con-ron", args.con_ron)]):
        require(run["name"] == name and re.fullmatch("[a-f0-9]{64}", sha)
                and run["sha256"] == sha and run["answer"] == "accepted"
                and args.lean_version and run["version"] == args.lean_version
                and run["exportKey"] == obj["exportKey"]
                and type(run["declarations"]) is int
                and run["declarations"] >= obj["records"], f"missing acceptance by {name}")

    require(type(obj["comparisons"]) is list and type(obj["pages"]) is list,
            "invalid comparison or page list")
    expected = set(map(tuple, args.expect))
    require(len(expected) == len(args.expect), "duplicate expected comparison")
    covered = names(obj["declarations"])
    folders = {row[0] for row in expected}
    pages = {"Project-Stats/", "Comparator/"}
    standard = {"propext", "Classical.choice", "Quot.sound"}
    for row in obj["comparisons"]:
        key = (row["challenge"], row["challengeModule"], row["solutionModule"], row["theorem"])
        require(key in expected, f"unexpected or duplicate comparison {key}")
        expected.remove(key)
        folder, challenge, solution, theorem = key
        require(re.fullmatch("[A-Z][a-zA-Z0-9]*", folder)
                and challenge == f"Comparator.{folder}.Challenge"
                and solution == f"Comparator.{folder}.Solution", f"invalid modules for {folder}")
        require(theorem in covered and row["verdict"] == "proved" and row["solution"] == "same"
                and row["conditionsMet"] is True and row["sorryFree"] is True
                and row["axiomsPermitted"] is True and not names(row["axiomsNotAllowed"])
                and names(row["permittedAxioms"]) == standard and names(row["axioms"]) <= standard,
                f"missing proof of {theorem}")
        target = f"Comparator/{folder}/"
        suffix = digest("\n".join(key).encode())
        require(row["headline"] == "Project-Stats/#bp-headline-" + suffix
                and row["index"] == "Comparator/#bp-result-" + suffix
                and row["target"] == target + "#bp-result-" + suffix
                and row["href"] == target + "#challenge-file", f"wrong links for {theorem}")
        pages.add(target)
    require(not expected, f"missing comparisons {expected}")
    project = args.project.resolve(strict=True)
    for entry in obj["inputs"]:
        folder = entry["name"]
        require(folder in folders, f"unexpected or duplicate input {folder}")
        folders.remove(folder)
        for field, file in [("challenge", "Challenge.lean"), ("solution", "Solution.lean"),
                            ("config", "comparator.json")]:
            path = project / "Comparator" / folder / file
            require(path.resolve(strict=True) == path and path.is_file()
                    and digest(path.read_bytes()) == entry[field], f"changed input {path}")
    require(not folders, f"missing inputs {folders}")
    for page in obj["pages"]:
        path = page["path"]
        require(path in pages, f"unexpected or duplicate page {path}")
        pages.remove(path)
        require(digest(read(path + "index.html")) == page["sha256"], f"page changed {path}")
    require(not pages, f"missing pages {pages}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("site", type=Path)
    parser.add_argument("--project", type=Path, required=True)
    for key in ["build", "sha256", "con-leche", "con-ron", "lean-version"]:
        parser.add_argument("--" + key, required=True)
    parser.add_argument("--expect", action="append", required=True, nargs=4,
                        metavar=("FOLDER", "CHALLENGE", "SOLUTION", "THEOREM"))
    try:
        check(parser.parse_args())
    except (ValueError, KeyError, TypeError, OSError, RecursionError) as exc:
        print(f"Replay evidence rejected: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
