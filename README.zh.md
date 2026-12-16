<div align="center">

# Qatlib · 量子信息基础

[English](README.md) · [论文库](https://quantum-atlas-ai.github.io/qatlib/papers.html?repo=QatlibQuantumInformation) · [论文勘误](https://quantum-atlas-ai.github.io/qatlib/papers.html?repo=QatlibQuantumInformation&tab=errata) · [依赖与编译](https://quantum-atlas-ai.github.io/qatlib/papers.html?tab=build) · [Apache-2.0](LICENSE)

</div>

> [!WARNING]
> **快速迭代中，尚不稳定。** 通过本地测试和逐条评审的成果会直接进入 `main`，此时整仓检查可能仍在运行。模块路径、定理陈述和证明范围都可能变化。需要复现时，请固定到已验证的提交。

本库研究量子测量、量子态复制和量子关联的基本限制，涵盖联合可测性、熵界、量子失协与克隆保真度。

[论文索引](metadata/papers.json)将原文版次、Lean 声明和证明范围关联起来。复用结论前，请核对定理的前提与尚未覆盖的情形。

## 使用本库

安装 [elan](https://github.com/leanprover/elan) 后，在仓库根目录执行命令。[工具链](lean-toolchain)固定为 Lean 4.35.0，唯一直接的 [Lake 依赖](lakefile.toml)是 [Qatlib v2026.12.10](https://github.com/quantum-atlas-ai/qatlib/releases/tag/v2026.12.10)。无需下载其他领域仓。

在给定的参数化克隆模型中，通用克隆机的最优保真度为 5/6。示例还验证了赤道态克隆的保真度上界 (2 + √2)/4。

```lean
import QatlibQuantumInformation.Papers.AxisymClone10.AxisymmetricIsometry

#check QatlibQuantumInformation.Papers.AxisymClone10.universal_cloner_optimal_fidelity
```

[定理源码](QatlibQuantumInformation/Papers/AxisymClone10/AxisymmetricIsometry.lean) · [调用示例](verification/AxisymClone10Consumer.lean)

只构建此模块时，先查看依赖，再获取所需缓存，最后运行 Lake。

```sh
python3 -B scripts/check.py plan --target QatlibQuantumInformation.Papers.AxisymClone10.AxisymmetricIsometry
python3 -B scripts/check.py cache --target QatlibQuantumInformation.Papers.AxisymClone10.AxisymmetricIsometry
lake build +QatlibQuantumInformation.Papers.AxisymClone10.AxisymmetricIsometry
```

## 论文与勘误

本库只选有原创理论结果的研究论文，至少要有一条能精确陈述、可用证明或反例检验的命题。纯实验、纯数值报告若没有这类命题，直接跳过。综述、调查文章、教程、讲义和教材仅用于追溯原始出处。

**核查论文自身的理论错误是本库的核心任务。** 我们检查假设、推导和边界情形。发现命题不成立时，在论文的 `errata` 中记录原文位置、受影响的主张、反例或推导，以及已核实的修正。证明有缺口本身不足以判定命题为假。

合入前逐条评定主张（Claim）并给出整篇评价，目标是 A（完整覆盖）。B、C 需写明部分成果及其边界。D 表示尚未证明，不能算作证明交付。反例与修正定理单独记录。

每篇[论文记录](metadata/papers)的 `errata` 字段保留核查结论，区分已确认、仅记录和核查无误。发现疑点时，请[提交问题](https://github.com/quantum-atlas-ai/QatlibQuantumInformation/issues/new)，注明原文版次、页码或公式编号，并附上依据。

### 获取原文

使用 Python 3.11 或更高版本，先列出[原文清单](workflow/batch-roster.json)中默认选取的条目，再下载对应版次。下载程序会核对每个文件的 SHA-256 摘要。

```sh
python3 -m venv ../QatlibQuantumInformation-paper-tools
. ../QatlibQuantumInformation-paper-tools/bin/activate
python -m pip install 'qatlas-cli==0.34.0'
python -B scripts/fetch_papers.py --list
python -B scripts/fetch_papers.py --download ../QatlibQuantumInformation-papers
```

## 验证

[版本记录](workflow/baseline.json)将 [Qatlib v2026.12.10](https://github.com/quantum-atlas-ai/qatlib/releases/tag/v2026.12.10) 与 [Metadata v2026.12.10](https://github.com/quantum-atlas-ai/qatlib-metadata/releases/tag/v2026.12.10) 配对。[Lake 清单](lake-manifest.json)锁定间接依赖。全部检查见[验证工作流](.github/workflows/verify.yml)。

如需验证整个库，依次运行静态检查、构建、公理审计和上面的调用示例。

```sh
python3 -B scripts/check.py lint
python3 -B scripts/check.py cache
lake build
python3 -B scripts/check.py audit
lake --no-build lean verification/AxisymClone10Consumer.lean
```

[Qatlib](https://github.com/quantum-atlas-ai/qatlib) · [Metadata v4](metadata/manifest.json) · [可选计算证书](https://github.com/quantum-atlas-ai/qatlib-certificates)
