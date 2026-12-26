"""Build or check the offline source archive. Only the explicit source files enter it."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import os
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZIP_STORED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
NAME = "three-gaussian-sensors"
ARCHIVE = NAME+".zip"
STAMP = (2026, 12, 26, 0, 0, 0)
MEMBERS = sorted([
    "Makefile", "README.md", "main.tex", "requirements.txt", "code/README.md",
    *("sections/"+part+".tex" for part in (
        "intro", "model", "outer", "codes", "entropy", "weights", "vertex",
        "local", "prices", "algebraic", "auxiliary", "interval", "quant", "references")),
    *("examples/"+data+".json" for data in (
        "diagonal223", "diagonal234", "digits", "edge", "free", "shared")),
    *("code/"+module+".py" for module in (
        "artifacts", "checks", "criterion", "exact_lp", "examples_check",
        "linear", "package", "prefix", "quadratic", "spectral")),
    *("results/"+report+".txt" for report in (
        "artifacts", "checks", "criterion", "examples_check", "prefix", "quadratic")),
    "results/certificates.json",
])


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return sha256(data).hexdigest()


def payload():
    require(len(MEMBERS) == len(set(MEMBERS)), "duplicates in source list")
    data = {}
    for name in MEMBERS:
        path = ROOT/name
        require(path.is_file() and path.resolve() == path, f"missing or linked file {name}")
        data[name] = path.read_bytes()
        require(data[name] and os.fsencode(ROOT) not in data[name], f"empty or local path in {name}")
    data["SOURCE.sha256"] = "".join(
        f"{digest(data[name])}  {name}\n" for name in MEMBERS).encode("ascii")
    return data


def verify_bundle(data):
    require((ROOT/"SOURCE.sha256").read_bytes() == data["SOURCE.sha256"], "source manifest")
    expected = [NAME+"/"+name for name in sorted(data)]
    with ZipFile(ROOT/ARCHIVE) as archive:
        require(archive.namelist() == expected, "archive inventory or order")
        require(archive.testzip() is None, "archive CRC failure")
        for item in archive.infolist():
            require(item.date_time == STAMP and item.compress_type == ZIP_STORED and
                    item.create_system == 3 and item.external_attr == (0o100644 << 16),
                    f"archive metadata mismatch for {item.filename}")
            name = item.filename[len(NAME)+1:]
            require(archive.read(item) == data[name], f"member mismatch for {name}")
    print(f"Checked {len(MEMBERS)} inputs and SOURCE.sha256 in {ARCHIVE}.", flush=True)


def create(data):
    (ROOT/"SOURCE.sha256").write_bytes(data["SOURCE.sha256"])
    with ZipFile(ROOT/ARCHIVE, mode="w", compression=ZIP_STORED) as archive:
        for name in sorted(data):
            entry = ZipInfo(NAME+"/"+name, STAMP)
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, data[name])
    verify_bundle(data)
    print(f"{digest((ROOT/ARCHIVE).read_bytes())}  {ARCHIVE}")


def rebuild(data):
    verify_bundle(data)
    (ROOT/"build").mkdir(exist_ok=True)
    # Use only the checked archive contents in a new directory below build/.
    with TemporaryDirectory(dir=ROOT/"build", prefix="clean-") as path:
        clean = Path(path)/NAME
        with ZipFile(ROOT/ARCHIVE) as archive:
            for name in sorted(data):
                target = clean/name
                target.parent.mkdir(exist_ok=True, parents=True)
                target.write_bytes(archive.read(NAME+"/"+name))
        require(not (clean/"build").exists() and not (clean/"main.pdf").exists(),
                "unexpected compiled input")
        subprocess.run(["sha256sum", "--quiet", "-c", "SOURCE.sha256"], cwd=clean, check=True)
        env = os.environ.copy()
        for key in ("MAKEFLAGS", "MFLAGS", "MAKELEVEL", "MAKEOVERRIDES", "TEXINPUTS"):
            env.pop(key, None)
        # Make reads TMPDIR before the first recipe creates build/tmp.
        env["TMPDIR"] = str(clean)
        print("Clean source hashes agree. Rebuilding offline.", flush=True)
        subprocess.run(["make", "-s", "--no-print-directory", "package", f"PYTHON={sys.executable}"],
                       cwd=clean, env=env, check=True)
        for name in ("main.pdf", "SOURCE.sha256", ARCHIVE):
            result = (clean/name).read_bytes()
            require(result == (ROOT/name).read_bytes(), f"rebuilt file differs: {name}")
            print(f"Identical {digest(result)}  {name}")
        for name in MEMBERS:
            require((clean/name).read_bytes() == data[name], f"changed source {name}")
        print("Clean source, generated reports, PDF and archive all agree byte for byte.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["create", "rebuild"])
    option = parser.parse_args()
    (create if option.command == "create" else rebuild)(payload())
