"""Run with Python 3.10+ in a standalone checkout. Uses only the standard library."""
from pathlib import Path
import argparse
import hashlib
import subprocess

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*cmd, capture=False):
    print("+", *cmd, flush=True)
    return subprocess.run(cmd, cwd=ROOT, check=True,
                          stdout=subprocess.PIPE if capture else None).stdout


def validate_sources():
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf8").splitlines():
        digest, name = line.split("  ", 1)
        file = (ROOT / name).resolve()
        if not file.is_relative_to(ROOT) or hashlib.sha256(file.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Unexpected file or checksum mismatch: {name}")


def audit():
    data = run("lake", "env", "lean", "-DautoImplicit=false",
               "-DrelaxedAutoImplicit=false", "scripts/Axioms.lean", capture=True)
    modules, names = set(), set()
    for line in data.decode("utf8").splitlines():
        module, name, axioms = line.split("\t")
        if axioms and (unexpected := set(axioms.split(",")) - ALLOWED):
            raise ValueError(f"{name} depends on {unexpected}")
        modules.add(module)
        names.add(name)
    expected = {".".join(file.relative_to(ROOT).with_suffix("").parts)
                for folder in ("Econometrics", "EconometricsExamples")
                for file in (ROOT / folder).rglob("*.lean")}
    # Some modules only re-export declarations from their imports.
    if not names or not modules <= expected | {"Econometrics", "EconometricsExamples"}:
        raise ValueError("Empty or unexpected axiom inventory")
    print(f"Checked {len(names)} distinct declaration names in {len(modules)} modules.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checksums", action="store_true", help="Verify the distributed source hashes.")
    args = parser.parse_args()
    if args.checksums:
        validate_sources()
    run("lake", "build")
    run("lake", "build", "--no-build")
    for file in [ROOT / "Quickstart.lean", *sorted((ROOT / "Workflows").glob("*.lean"))]:
        run("lake", "env", "lean", "-DautoImplicit=false",
            "-DrelaxedAutoImplicit=false", file.relative_to(ROOT).as_posix())
    audit()


if __name__ == "__main__":
    main()
