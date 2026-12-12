# Qatlib Quantum Information

Lean 4 formalizations of results in quantum information foundations, with paper-level Metadata v4, reusable domain concepts, ordinary downstream consumers, and independent axiom auditing.

This domain library covers four fields from the Qatlib 10,000-paper intake plan (`QatlibQuantumInformation`: D08, D09, D13, D15; 412 tracked papers across Batches 1–53) and pins the published `Qatlib` dependency (`5d52b36c7d971c91b333adb9fa74cdfd7024288c`) and `qatlib-metadata` (`v4.0.4` / `0072e04454e57e14cbed7e3cdf62c8eeb9e83b5f`).

- **Roadmap**: [Issue #2](https://github.com/Agony5757/QatlibQuantumInformation/issues/2)
- **Active short-term plan**: [Issue #3](https://github.com/Agony5757/QatlibQuantumInformation/issues/3)
- **Verification ledger**: [Issue #4](https://github.com/Agony5757/QatlibQuantumInformation/issues/4)

The frozen paper roster lives in [`workflow/batch-roster.json`](workflow/batch-roster.json), batch screening records live under `workflow/screening-batches/`, and per-paper source reviews live under `workflow/source-reviews/`.

## Obtain the papers

[`workflow/batch-roster.json`](workflow/batch-roster.json) is the portable reading list for admitted papers. Each entry records the field, Paper ID, QAtlas registry ID, exact arXiv edition, PDF SHA-256, and source locators. Run the following from the repository root with Python 3.11+, Git, and internet access (PDF retrieval requires no QAtlas login):

```sh
python3 -m venv .paper-tools
. .paper-tools/bin/activate
python -m pip install 'qatlas-cli==0.34.0'
python scripts/fetch_papers.py --list
python scripts/fetch_papers.py --download .papers
```

The command invokes `qatlas parser <versioned-arxiv-id> -o <directory>` for each entry and checks the PDF header and SHA-256 against [`workflow/batch-roster.json`](workflow/batch-roster.json) before saving. Re-running verifies existing files, and `.github/workflows/paper-sources.yml` repeats empty-directory retrieval on GitHub Actions whenever the roster or downloader changes.

To verify QAtlas work IDs or fetch reading Markdown, configure your registry login once:

```sh
qatlas config set server_url https://qatlas.chenzhaoyun.com
qatlas auth login
python scripts/fetch_papers.py --check-registry
qatlas paper get markdown 1410.1148v2 --output .papers/JointMeasEUR15.md
```

## Build and Verification

```bash
python3 -B scripts/check.py cache
lake build
python3 -B scripts/check.py lint
python3 -B scripts/check.py audit
find verification -name '*.lean' -print0 | xargs -0 -r -n 1 lake --no-build lean
```

## Metadata

Each formalized paper has an independent record under `metadata/papers/`, reusable domain concepts live under `metadata/units/Concepts/`, and `workflow/work-identities.json` tracks bibliographic identities and fixed-edition digests. Running `scripts/export_metadata.py --reference <qatlib-metadata-v4.0.4>` rebuilds `metadata/papers.json`, `metadata/units.json`, `metadata/theorems.json`, `metadata/theorems/`, and `metadata/reader/`.

## 中文

本库是 Qatlib 领域库计划中的 **量子信息基础（`QatlibQuantumInformation`）** 独立仓，涵盖 D08（不相容观测、联合可测性与不确定关系）、D09（量子失谐及超越纠缠的关联）、D13（量子克隆、广播与可分发性）和 D15（离散 Wigner 函数与准概率表示）四个工作领域（总清册 412 篇，第 1–53 批规划见 [Issue #2](https://github.com/Agony5757/QatlibQuantumInformation/issues/2)，台账见 [Issue #4](https://github.com/Agony5757/QatlibQuantumInformation/issues/4)），锁定公开 `Qatlib`（`5d52b36c`）与 `qatlib-metadata`（`v4.0.4`），自持 Lean 源码、独立公理闭包审计、普通下游消费者、四维覆盖评审与 Metadata v4 索引/阅读分片。
