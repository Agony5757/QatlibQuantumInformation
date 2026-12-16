# 量子信息基础

[English](README.md) · [规划 #2](https://github.com/quantum-atlas-ai/QatlibQuantumInformation/issues/2) · [台账 #4](https://github.com/quantum-atlas-ai/QatlibQuantumInformation/issues/4) · [Apache-2.0](LICENSE)

本仓研究联合可测性、熵界、量子失协和量子克隆。 [论文索引](metadata/papers.json)有 76 条登记。部分论文只覆盖选定结论，范围与缺口见各篇记录。

新增形式化只面向原始研究论文。综述、调查文章、教程、讲义和教科书用于查找原始出处，保留引用和历史记录，不作为新的形式化目标。

各领域仓独立构建。Qatlib 提供通用定义、算法接口与 Zoo 论文。这里保留领域论文的原文主张和证明。跨论文引用可在 Metadata 查询，其他领域仓无需安装。[可选计算证书](https://github.com/quantum-atlas-ai/qatlib-certificates)按需领取。

[版本锁](workflow/baseline.json)固定 Qatlib v2026.12.10 和 Metadata v2026.12.10，数据格式为 v4。

## 实际调用

安装 [elan](https://github.com/leanprover/elan)，在仓库根目录按 [lean-toolchain](lean-toolchain) 和 [Lake 锁文件](lake-manifest.json) 构建指定模块。当前直接依赖只有 [Qatlib](https://github.com/quantum-atlas-ai/qatlib)。

```sh
python3 -B scripts/check.py plan --target QatlibQuantumInformation.Papers.AxisymClone10.AxisymmetricIsometry
python3 -B scripts/check.py cache --target QatlibQuantumInformation.Papers.AxisymClone10.AxisymmetricIsometry
lake build +QatlibQuantumInformation.Papers.AxisymClone10.AxisymmetricIsometry
```

```lean
import QatlibQuantumInformation.Papers.AxisymClone10.AxisymmetricIsometry
```

[消费者示例](verification/AxisymClone10Consumer.lean) · 在 AxisymClone10 的参数化模型中，验证通用克隆保真度上界 5/6 和赤道态保真度上界 (2 + √2)/4。

## 固定版论文

[原文清单](workflow/batch-roster.json)记录本例所选范围。需要 Python 3.11 以上版本。先从仓库根目录列单，再按相同选择批量下载并核对 SHA-256。

```sh
python3 -m venv ../QatlibQuantumInformation-paper-tools
. ../QatlibQuantumInformation-paper-tools/bin/activate
python -m pip install 'qatlas-cli==0.34.0'
python -B scripts/fetch_papers.py --list
python -B scripts/fetch_papers.py --download ../QatlibQuantumInformation-papers
```

## 完整验收

首次构建还需准备锁定的上游。以下命令用于整仓验证，完整门禁见 [GitHub Actions](.github/workflows/verify.yml)。

```sh
python3 -B scripts/check.py lint
python3 -B scripts/check.py cache
lake build
python3 -B scripts/check.py audit
lake --no-build lean verification/AxisymClone10Consumer.lean
```

[工具与上游版本](workflow/baseline.json) · [Metadata v4](metadata/manifest.json) · [Qatlib](https://github.com/quantum-atlas-ai/qatlib)
