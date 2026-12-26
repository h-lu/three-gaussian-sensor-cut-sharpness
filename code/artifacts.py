"""Check the final LaTeX log and locate every statement and equation in the PDF."""
from pathlib import Path
import re
import subprocess

from pypdf import PdfReader

from linear import require

ROOT = Path(__file__).resolve().parents[1]
TITLE = "When are cuts sharp for three Gaussian sensors?"
AUTHOR = "Haibo Lu"
AFFILIATION = "Shanghai Institute of Technology"
KINDS = {"def": "Definition", "th": "Theorem", "cor": "Corollary",
         "lem": "Lemma", "prop": "Proposition"}


def poppler(*args):
    p = subprocess.run(args, cwd=ROOT, capture_output=True, check=True, text=True)
    require(not p.stderr.strip(), p.stderr)
    return p.stdout


def page_checks():
    pdf = PdfReader(ROOT/"main.pdf", strict=True)
    require(not pdf.is_encrypted, "encrypted PDF")
    require(pdf.metadata.title == TITLE and pdf.metadata.author == AUTHOR, "title or author")
    text = poppler("pdftotext", "-layout", "main.pdf", "-")
    pages = text.rstrip("\f").split("\f")
    require(len(pdf.pages) == len(pages) and all(p.strip() for p in pages), "PDF page count")
    require("??" not in text and "\ufffd" not in text, "missing text in extracted PDF")
    require(TITLE.upper() in pages[0] and AUTHOR.upper() in pages[0], "front page")
    require(AFFILIATION in text, "author affiliation")
    require("OpenAI Codex (GPT-6)" in text and "Use of artificial intelligence" in text,
            "AI disclosure")
    citations = set()
    destinations = pdf.named_destinations
    links = 0
    for page in pdf.pages:
        for box in [page.mediabox, page.cropbox]:
            require(abs(float(box.width)-595.276) < 0.02 and
                    abs(float(box.height)-841.89) < 0.02, "page size")
        require(page.rotation == 0, "page rotation")
        for link in page.get("/Annots", []):
            action = link.get_object()["/A"]
            if action.get("/S") == "/URI":
                citations.add(str(action["/URI"]))
            else:
                require(action.get("/S") == "/GoTo" and str(action["/D"]) in destinations,
                        "unresolved internal PDF link")
                links += 1
    refs = (ROOT/"sections/references.tex").read_text()
    arxiv = {"https://arxiv.org/abs/"+v for v in re.findall(r"\\arxiv\{([\d.v]+)\}", refs)}
    doi = set(re.findall(r"\\href\{(https://doi.org/[^}]+)\}", refs))
    require(len(arxiv) == 11 and len(doi) == 7 and citations == arxiv | doi, "source links")
    fonts = poppler("pdffonts", "main.pdf").splitlines()[2:]
    require(fonts and all(row.split()[-5] == "yes" and "Type 3" not in row for row in fonts),
            "unembedded or bitmap font")
    print(TITLE)
    print(f"{AUTHOR}, {AFFILIATION}. AI statement present.")
    print(f"{len(pages)} A4 pages, {len(fonts)} embedded fonts, {links} resolved internal links.")
    print(f"{len(arxiv)} arXiv and {len(doi)} journal DOI targets agree with the source.")
    return pdf, destinations, pages


def source_checks(pdf, destinations, pages):
    master = (ROOT/"main.tex").read_text()
    references = re.findall(r"\\input\{([^}]+)\}", master)
    parts = {name+".tex": (ROOT/(name+".tex")).read_text() for name in references}
    require(set(parts) == {p.relative_to(ROOT).as_posix()
                           for p in (ROOT/"sections").glob("*.tex")}, "section inventory")
    body = "\n".join(parts.values())
    abstract = master.split(r"\begin{abstract}")[1].split(r"\end{abstract}")[0]
    count = len(abstract.split())
    require(count <= 150, "abstract length")
    log = (ROOT/"build/tex/main.log").read_text()
    errors = re.findall(r"^.*(?:Warning|Overfull|Underfull|Missing character|^!).*$", log, re.M)
    require(not errors, "\n".join(errors))
    aux = (ROOT/"build/tex/main.aux").read_text()
    cites = set(re.findall(r"\\citation\{([^}]+)\}", aux))
    require(cites == set(re.findall(r"\\bibitem\{([^}]+)\}", body)), "uncited references")
    labels = re.findall(r"\\newlabel\{([^}]+)\}\{\{([^}]+)\}\{(\d+)\}", aux)
    source_labels = re.findall(r"\\label\{([^}]+)\}", body)
    require(sorted(source_labels) == sorted(a for a, _, _ in labels), "label mismatch")
    require(len(set(source_labels)) == len(source_labels), "duplicate label")
    require(set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", body)) <= set(source_labels),
            "unknown source reference")
    print(f"Abstract has {count} whitespace-separated tokens. Final TeX log clean.")
    locations = []
    equations = 0
    for key, number, page in labels:
        kind = key.split(":")[0]
        if kind == "sec":
            continue
        page = int(page)
        if kind == "eq":
            require(f"({number})" in pages[page-1], f"equation {key} missing on page {page}")
            dest = "equation."+number
            equations += 1
        else:
            text = KINDS[kind]+" "+number
            dest = "theorem."+number
            require(re.search(r"^\s*"+re.escape(text)+r"\.", pages[page-1], re.M),
                    f"{key} missing on page {page}")
            needle = r"\label{"+key+"}"
            file, line = next((name, n) for name, contents in parts.items()
                              for n, value in enumerate(contents.splitlines(), 1) if needle in value)
            locations.append(f"{text:20} page {page:2}   {file}:{line}   {key}")
        require(pdf.get_destination_page_number(destinations[dest])+1 == page,
                f"PDF destination mismatch for {key}")
    actual = re.findall(r"\\begin\{(?:definition|theorem|corollary|lemma|proposition)\}", body)
    require(len(actual) == len(locations), "unnumbered statement in index")
    print(f"{len(locations)} statements and {equations} labeled equations located in the PDF.")
    print()
    print("\n".join(locations))


if __name__ == "__main__":
    source_checks(*page_checks())
