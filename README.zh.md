# 量子电路与编译

[English](README.md) · [规划 #1](https://github.com/quantum-atlas-ai/QatlibQuantumCircuits/issues/1) · [台账 #112](https://github.com/quantum-atlas-ai/QatlibQuantumCircuits/issues/112) · [Apache-2.0](LICENSE) · [NOTICE](NOTICE)

本仓研究量子门综合、线路连通性和电路变换的正确性。 [论文索引](metadata/papers.json)有 432 条登记。部分论文只覆盖选定结论，范围与缺口见各篇记录。

新增形式化只面向原始研究论文。综述、调查文章、教程、讲义和教科书用于查找原始出处，保留引用和历史记录，不作为新的形式化目标。

本仓负责 727 篇候选。[原 830 篇清册](workflow/intake.json)保留历史批号。第 66–78 批仅供追溯，其中 A25 的 103 篇改由[量子纠错仓](https://github.com/quantum-atlas-ai/QatlibQuantumErrorCorrection/issues/1)第 93–105 批负责。本仓第 105 批验收其余 727 篇。

各领域仓独立构建。Qatlib 提供通用定义、算法接口与 Zoo 论文。这里保留领域论文的原文主张和证明。跨论文引用可在 Metadata 查询，其他领域仓无需安装。[可选计算证书](https://github.com/quantum-atlas-ai/qatlib-certificates)按需领取。

[版本锁](workflow/baseline.json)固定 [Qatlib v2026.12.10](https://github.com/quantum-atlas-ai/qatlib/releases/tag/v2026.12.10) 和 [Metadata v2026.12.10](https://github.com/quantum-atlas-ai/qatlib-metadata/releases/tag/v2026.12.10)，数据格式仍为 v4。SpinOrbit20 直接导入共享的比特翻转定义。光学模型使用翻转概率，共享通道接收其互补概率。见[普通消费者](verification/SpinOrbitBitFlipConsumer.lean)。

## 实际调用

安装 [elan](https://github.com/leanprover/elan)，在仓库根目录按 [lean-toolchain](lean-toolchain) 和 [Lake 锁文件](lake-manifest.json) 构建指定模块。当前直接依赖只有 [Qatlib](https://github.com/quantum-atlas-ai/qatlib)。

```sh
python3 -B scripts/check.py plan --target QatlibQuantumCircuits.Papers.AncillaCT12.ControlledError
python3 -B scripts/check.py cache --target QatlibQuantumCircuits.Papers.AncillaCT12.ControlledError
lake build +QatlibQuantumCircuits.Papers.AncillaCT12.ControlledError
```

```lean
import QatlibQuantumCircuits.Papers.AncillaCT12.ControlledError
```

[消费者示例](verification/Batch01Consumer.lean) · 用 AncillaCT12 的前提，把复相位近似误差 ε 转为受控误差平方上界 ε² + 2ε。

## 固定版论文

[原文清单](workflow/batch-roster.json)记录本例所选范围。需要 Python 3.11 以上版本。先从仓库根目录列单，再按相同选择批量下载并核对 SHA-256。 指定批次时改用 `--batch N`。

```sh
python3 -m venv ../QatlibQuantumCircuits-paper-tools
. ../QatlibQuantumCircuits-paper-tools/bin/activate
python -m pip install 'qatlas-cli==0.34.0'
python -B scripts/fetch_papers.py --check
python -B scripts/fetch_papers.py --list --latest
python -B scripts/fetch_papers.py --download ../QatlibQuantumCircuits-papers --latest
```

## 完整验收

首次构建还需准备锁定的上游。以下命令用于整仓验证，完整门禁见 [GitHub Actions](.github/workflows/verify.yml)。

```sh
python3 -B scripts/check.py lint
python3 -B scripts/check.py cache
lake build
python3 -B scripts/check.py audit
lake --no-build lean verification/Batch01Consumer.lean
```

[工具与上游版本](workflow/baseline.json) · [Metadata v4](metadata/manifest.json) · [Qatlib](https://github.com/quantum-atlas-ai/qatlib)
