"""Build the self-contained manuscript with pdfLaTeX. No network or shell escape."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import shutil
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "source"
DESTINATION = ROOT / "paper.pdf"


def build():
    work = ROOT / "work" / "build"
    work.mkdir(exist_ok=True, parents=True)
    env = dict(os.environ, SOURCE_DATE_EPOCH="1797897600", TZ="UTC",
               FORCE_SOURCE_DATE="1")
    with TemporaryDirectory(dir=work, prefix="tex-") as directory:
        out = Path(directory)
        for num in range(1, 5):
            command = ["pdflatex", "-halt-on-error", "-file-line-error", "-recorder",
                       "-interaction=nonstopmode", "-no-shell-escape",
                       f"-output-directory={out}", "main.tex"]
            run = subprocess.run(command, cwd=SOURCE, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, env=env)
            (work / f"run{num}.log").write_bytes(run.stdout)
            if run.returncode:
                print(run.stdout.decode(errors="replace")[-1800:])
                raise SystemExit(run.returncode)
        for suffix in ["aux", "fls", "log", "out"]:
            shutil.copyfile(out / f"main.{suffix}", work / f"main.{suffix}")
        log = (out / "main.log").read_text(errors="replace")
        defects = re.findall(r"^.*(?:Warning:|Overfull |undefined references|"
                             r"Missing character:|duplicate ignored|fatal error).*$",
                             log, flags=re.M | re.I)
        if defects:
            raise SystemExit("Unresolved typesetting diagnostics\n" + "\n".join(defects))
        target = out / "main.pdf"
        if "--check" in sys.argv:
            if target.read_bytes() != DESTINATION.read_bytes():
                raise SystemExit("Different PDF bytes. Check TeX distribution and font versions.")
            print("The rebuilt PDF matches paper.pdf byte for byte.")
        else:
            shutil.copyfile(target, DESTINATION)
        print(re.search(r"Outputwrittenon.*?\((\d+)pages?,(\d+)bytes\)",
                        "".join(log.split())).group(1), "pages")
        print("No overfull boxes, unresolved references or TeX warnings.")
        for entry in log.splitlines():
            if "Underfull" in entry:
                print(entry)


if __name__ == "__main__":
    build()
