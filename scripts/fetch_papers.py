"""List the frozen paper roster or retrieve original PDFs with qatlas-cli."""
import argparse
import hashlib
import json
import re
import subprocess
import sys
import time
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
ARXIV = r"(?:[0-9]{4}\.[0-9]{4,5}|[A-Za-z][A-Za-z0-9.-]*/[0-9]{7})"


def load(path):
    return json.loads(path.read_text(encoding="utf-8"))


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def historical_papers():
    """Paper IDs of the historical transfer, which carries its own frozen source evidence."""
    manifest = load(ROOT / "metadata/manifest.json")
    receipt_path = ROOT / "metadata/transition.json"
    if digest(receipt_path) != manifest["transition_sha256"]:
        raise ValueError("Metadata transition receipt digest differs from the manifest")
    archive = ROOT / "workflow/qatlib-transfer/manifest.json"
    if digest(archive) != load(receipt_path)["transfer_sha256"]:
        raise ValueError("Transfer archive digest differs from the transition receipt")
    return {row["paper"] for row in load(archive)["papers"].values()
            if row["transfer_kind"] == "historical"}


def roster(paper_ids=None):
    batch = load(ROOT / "workflow/batch-roster.json")
    papers = batch["papers"]
    if not isinstance(papers, list) or not papers:
        raise ValueError("empty or invalid batch roster paper list")
    metadata = ROOT / "metadata"
    index = metadata / "papers.json"
    published = set(load(index)) if index.exists() else set()
    details = {p.stem for p in (metadata / "papers").glob("*.json")}
    if published != details:
        raise ValueError(f"Paper index differs from its records: {sorted(published ^ details)}")
    ids, works, atlas_ids = set(), set(), set()
    for paper in papers:
        pid = paper["paper_id"]
        work = paper["arxiv_id"]
        qa = paper["qatlas_id"]
        edition = paper["source_version"]
        expected_sha = paper["source_pdf_sha256"]
        url = paper.get("source_url", f"https://arxiv.org/pdf/{edition}")
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]{0,14}", pid) or not re.fullmatch(ARXIV, work):
            raise ValueError(f"invalid Paper or arXiv ID: {pid}, {work}")
        if not re.fullmatch(r"qa_[a-z0-9]+", qa) or not paper["title"].strip():
            raise ValueError(f"{pid}: missing QAtlas identity or title")
        if not re.fullmatch(re.escape(work) + r"v[1-9][0-9]*", edition):
            raise ValueError(f"{pid}: expected the exact arXiv edition of {work}")
        if url not in {f"https://arxiv.org/pdf/{edition}", f"https://arxiv.org/abs/{edition}"}:
            raise ValueError(f"{pid}: invalid fixed source URL {url}")
        if not re.fullmatch(r"[0-9a-f]{64}", expected_sha):
            raise ValueError(f"{pid}: invalid PDF SHA-256")
        if pid in ids or work in works or qa in atlas_ids:
            raise ValueError(f"{pid}: duplicate paper identity")
        ids.add(pid)
        works.add(work)
        atlas_ids.add(qa)
        if pid not in published:
            continue  # Selected papers can be downloaded before formalization.
        detail = load(metadata / "papers" / f"{pid}.json")
        original = detail["source"]
        if (detail["id"], detail["title"], detail["arxiv_id"], work + original["version"],
            original["sha256"]) != (pid, paper["title"], work, edition, expected_sha):
            raise ValueError(f"{pid}: batch roster and Metadata disagree on identity or fixed source")
    if published - ids - historical_papers():
        raise ValueError(f"published papers missing from batch roster: {sorted(published - ids)}")
    if paper_ids:
        unknown = [pid for pid in paper_ids if pid not in ids]
        if unknown:
            raise ValueError(f"unknown Paper ID(s): {', '.join(unknown)}")
        wanted = set(paper_ids)
        papers = [p for p in papers if p["paper_id"] in wanted]
    return papers


def matches(path, expected):
    if not path.is_file():
        return False
    with path.open("rb") as stream:
        if stream.read(5) != b"%PDF-":
            return False
        stream.seek(0)
        return hashlib.file_digest(stream, "sha256").hexdigest() == expected


def fetch(paper, directory):
    edition = paper["source_version"]
    expected = paper["source_pdf_sha256"]
    filename = edition.replace("/", "__") + ".pdf"
    target = directory / filename
    if matches(target, expected):
        print(f"verified existing {edition} {expected}")
        return False
    max_attempts = 6
    for attempt in range(max_attempts):
        with TemporaryDirectory(dir=directory) as tmp:
            try:
                subprocess.run(["qatlas", "parser", edition, "-o", tmp], check=True)
            except subprocess.CalledProcessError:
                if attempt + 1 >= max_attempts:
                    raise
                delay = 10 * (2 ** attempt)
                print(
                    f"retrying {edition} in {delay}s (attempt {attempt + 2}/{max_attempts})",
                    file=sys.stderr,
                    flush=True,
                )
                time.sleep(delay)
                continue
            pdf = Path(tmp) / filename
            if not matches(pdf, expected):
                raise ValueError(f"{edition}: downloaded PDF differs from the frozen SHA-256 {expected}")
            pdf.replace(target)
            print(f"verified {edition} {expected}", flush=True)
            return True
    raise RuntimeError(f"unreachable retry loop exit for {edition}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--list", action="store_true", help="check and list paper identities, editions and digests")
    mode.add_argument("--check-registry", action="store_true", help="verify QAtlas IDs using your configured server login")
    mode.add_argument("--download", type=Path, metavar="DIR", help="write checksum-verified PDFs to DIR")
    parser.add_argument("--paper", action="append", dest="papers", help="restrict to one or more Paper IDs")
    args = parser.parse_args()
    try:
        papers = roster(args.papers)
        if args.list:
            print("Field\tPaper ID\tQAtlas ID\tarXiv edition\tSHA-256\tTitle")
            for paper in papers:
                print(
                    paper["field"],
                    paper["paper_id"],
                    paper["qatlas_id"],
                    paper["source_version"],
                    paper["source_pdf_sha256"],
                    paper["title"],
                    sep="\t",
                )
        elif args.check_registry:
            for paper in papers:
                raw = subprocess.check_output(["qatlas", "paper", "get", "metadata", paper["qatlas_id"]])
                entry = json.loads(raw)
                if (entry["paper_id"], entry["arxiv_id"]) != (paper["qatlas_id"], paper["arxiv_id"]):
                    raise ValueError(f"{paper['paper_id']}: QAtlas registry identity mismatch")
                print(f"{paper['paper_id']} {entry['paper_id']} {entry['arxiv_id']}")
        else:
            args.download.mkdir(parents=True, exist_ok=True)
            for idx, paper in enumerate(papers):
                downloaded = fetch(paper, args.download)
                if downloaded and idx + 1 < len(papers):
                    time.sleep(3.2)
    except (OSError, ValueError, TypeError, KeyError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"Paper retrieval failed: {error}\n")


if __name__ == "__main__":
    main()
