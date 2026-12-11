# Qatlib Quantum Information

Lean 4 formalizations of results in quantum information foundations, with paper-level Metadata v4, reusable domain concepts, ordinary downstream consumers, and independent axiom auditing.

This domain library covers four fields from the Qatlib 10,000-paper intake plan (`QatlibQuantumInformation`) and pins the published `Qatlib` dependency (`5d52b36c7d971c91b333adb9fa74cdfd7024288c`) and `qatlib-metadata` (`v4.0.4`):

- **D08** (`JointMeasEUR15`, arXiv:1410.1148v2): Joint measurability, steering, and entropic uncertainty.
- **D09** (`DiscordUpper12`, arXiv:1111.3837v4): Necessary and sufficient condition for saturating the upper bound of quantum discord.
- **D13** (`AxisymmetricClone10`, arXiv:1007.0780v3): Optimal cloning of qubits given by arbitrary axisymmetric distribution on the Bloch sphere.
- **D15** (`WignerPermSym16`, arXiv:1504.03773v2): Permutation symmetry determines the discrete Wigner function.

The candidate roster and per-paper source reviews live under `workflow/`.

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

本库是 Qatlib 领域库计划中的 **量子信息基础（`QatlibQuantumInformation`）** 独立仓，涵盖 D08（不相容观测、联合可测性与不确定关系）、D09（量子失谐及超越纠缠的关联）、D13（量子克隆、广播与可分发性）和 D15（离散 Wigner 函数与准概率表示）四个工作领域，锁定公开 `Qatlib`（`5d52b36c`）与 `qatlib-metadata`（`v4.0.4`），自持 Lean 源码、独立公理闭包审计、普通下游消费者、四维覆盖评审与 Metadata v4 索引/阅读分片。
