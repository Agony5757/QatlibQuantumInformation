<div align="center">

# Qatlib · Foundations of quantum information

[简体中文](README.zh.md) · [Papers](https://quantum-atlas-ai.github.io/qatlib/en/papers.html?repo=QatlibQuantumInformation) · [Findings](https://quantum-atlas-ai.github.io/qatlib/en/papers.html?repo=QatlibQuantumInformation&tab=errata) · [Dependencies & builds](https://quantum-atlas-ai.github.io/qatlib/en/papers.html?tab=build) · [Apache-2.0](LICENSE)

</div>

> [!WARNING]
> **Rapid development · Unstable.** Changes land on `main` after local checks and claim review. Repository-wide checks may still be running. Module paths, theorem statements and coverage can change. Pin a verified commit for reproducible work.

The library studies the limits of measuring, copying and correlating quantum states. It covers joint measurability, entropic bounds, quantum discord and cloning fidelity.

The [paper index](metadata/papers.json) links each record to its source edition, Lean declarations and proof coverage. Check the hypotheses and remaining gaps before reusing a result.

## Using this library

Install [elan](https://github.com/leanprover/elan) and run the commands from the repository root. The [toolchain](lean-toolchain) selects Lean 4.35.0. [Qatlib v2026.12.10](https://github.com/quantum-atlas-ai/qatlib/releases/tag/v2026.12.10) is the only direct [Lake dependency](lakefile.toml). You can build this library without cloning other domain repositories.

In the parameterized cloning model, the universal cloner has optimal fidelity 5/6. The example also checks the equatorial bound (2 + √2)/4.

```lean
import QatlibQuantumInformation.Papers.AxisymClone10.AxisymmetricIsometry

#check QatlibQuantumInformation.Papers.AxisymClone10.universal_cloner_optimal_fidelity
```

[Theorem source](QatlibQuantumInformation/Papers/AxisymClone10/AxisymmetricIsometry.lean) · [Worked example](verification/AxisymClone10Consumer.lean)

To build just this module, inspect its dependencies, fetch the required cache entries and then run Lake.

```sh
python3 -B scripts/check.py plan --target QatlibQuantumInformation.Papers.AxisymClone10.AxisymmetricIsometry
python3 -B scripts/check.py cache --target QatlibQuantumInformation.Papers.AxisymClone10.AxisymmetricIsometry
lake build +QatlibQuantumInformation.Papers.AxisymClone10.AxisymmetricIsometry
```

## Papers and findings

We select original research with at least one theoretical claim that can be stated precisely and tested by proof or counterexample. We skip purely empirical reports without such claims. Reviews, surveys, tutorials, lecture notes and textbooks help us locate primary sources.

**Checking the paper itself is a core task.** We test assumptions, proof steps and boundary cases. When a claim fails, we record the source location, affected claims, counterexample or derivation and any verified correction in the paper’s `errata`. A proof gap alone does not refute a claim.

We grade each claim and the paper before integration. We aim for A (full coverage). B and C identify partial results and their limits. D marks an unproved target and cannot count as a delivered proof. A counterexample or a corrected theorem is a separate result.

Each [paper record](metadata/papers) stores findings in `errata`. The record distinguishes confirmed defects, documented observations and cases where review found no defect. [Open an issue](https://github.com/quantum-atlas-ai/QatlibQuantumInformation/issues/new) with the source edition, page or equation, and supporting evidence.

### Source editions

With Python 3.11 or later, list the default selection from the [source list](workflow/batch-roster.json) before downloading. The downloader verifies each file against its recorded SHA-256 digest.

```sh
python3 -m venv ../QatlibQuantumInformation-paper-tools
. ../QatlibQuantumInformation-paper-tools/bin/activate
python -m pip install 'qatlas-cli==0.34.0'
python -B scripts/fetch_papers.py --list
python -B scripts/fetch_papers.py --download ../QatlibQuantumInformation-papers
```

## Verification

The [version record](workflow/baseline.json) pairs [Qatlib v2026.12.10](https://github.com/quantum-atlas-ai/qatlib/releases/tag/v2026.12.10) with [Metadata v2026.12.10](https://github.com/quantum-atlas-ai/qatlib-metadata/releases/tag/v2026.12.10). The [Lake manifest](lake-manifest.json) fixes transitive dependencies. The [verification workflow](.github/workflows/verify.yml) lists all checks.

For a full build, check the library and its axioms, then run the example above.

```sh
python3 -B scripts/check.py lint
python3 -B scripts/check.py cache
lake build
python3 -B scripts/check.py audit
lake --no-build lean verification/AxisymClone10Consumer.lean
```

[Qatlib](https://github.com/quantum-atlas-ai/qatlib) · [Metadata v4](metadata/manifest.json) · [Optional certificates](https://github.com/quantum-atlas-ai/qatlib-certificates)
