# Quantum circuits and compilation

[简体中文](README.zh.md) · [Plan #1](https://github.com/quantum-atlas-ai/QatlibQuantumCircuits/issues/1) · [Ledger #112](https://github.com/quantum-atlas-ai/QatlibQuantumCircuits/issues/112) · [Apache-2.0](LICENSE) · [NOTICE](NOTICE)

This library covers gate synthesis, connectivity constraints and correctness of circuit transformations. The [paper index](metadata/papers.json) contains 432 records. Some cover selected results only. Each record describes its scope and open obligations.

We formalize original research papers. Reviews, surveys, tutorials, lecture notes and textbooks help locate primary sources. They remain available for citation and do not count as new formalization targets.

The [original 830-work intake](workflow/intake.json) preserves all batch numbers. This repository now reviews 727 candidates. Batches 66–78 are archived. [Quantum Error Correction](https://github.com/quantum-atlas-ai/QatlibQuantumErrorCorrection/issues/1) owns their 103 A25 works, in batches 93–105. Batch 105 here audits the remaining 727.

Build this domain library independently. Qatlib provides common definitions, algorithm interfaces and Zoo papers. Domain-specific results and their evidence live here. Consult Metadata for references without installing other domain repositories. [Optional certificates](https://github.com/quantum-atlas-ai/qatlib-certificates) are available separately.

The [version lock](workflow/baseline.json) pairs [Qatlib v2026.12.10](https://github.com/quantum-atlas-ai/qatlib/releases/tag/v2026.12.10) with [Metadata v2026.12.10](https://github.com/quantum-atlas-ai/qatlib-metadata/releases/tag/v2026.12.10), schema v4. SpinOrbit20 imports the shared bit-flip definition directly. Its optical parameter is the flip probability. The shared channel takes the complementary probability. See the [consumer](verification/SpinOrbitBitFlipConsumer.lean).

## Using a result

Install [elan](https://github.com/leanprover/elan) and work in the repository root. Use the pinned [Lean toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json). The only direct package dependency is [Qatlib](https://github.com/quantum-atlas-ai/qatlib).

```sh
python3 -B scripts/check.py plan --target QatlibQuantumCircuits.Papers.AncillaCT12.ControlledError
python3 -B scripts/check.py cache --target QatlibQuantumCircuits.Papers.AncillaCT12.ControlledError
lake build +QatlibQuantumCircuits.Papers.AncillaCT12.ControlledError
```

```lean
import QatlibQuantumCircuits.Papers.AncillaCT12.ControlledError
```

[Consumer example](verification/Batch01Consumer.lean) · Under the hypotheses of AncillaCT12, a phase approximation with error ε gives a squared controlled error bound of ε² + 2ε.

## Pinned papers

The [source roster](workflow/batch-roster.json) records the selected editions. From the repository root, use Python 3.11 or later to list and download the same selection. The downloader verifies SHA-256 digests. Use `--batch N` to select a numbered batch instead.

```sh
python3 -m venv ../QatlibQuantumCircuits-paper-tools
. ../QatlibQuantumCircuits-paper-tools/bin/activate
python -m pip install 'qatlas-cli==0.34.0'
python -B scripts/fetch_papers.py --check
python -B scripts/fetch_papers.py --list --latest
python -B scripts/fetch_papers.py --download ../QatlibQuantumCircuits-papers --latest
```

## Full verification

The first build also prepares locked upstream dependencies. For library-wide verification, use the commands below. The full set of checks is in [GitHub Actions](.github/workflows/verify.yml).

```sh
python3 -B scripts/check.py lint
python3 -B scripts/check.py cache
lake build
python3 -B scripts/check.py audit
lake --no-build lean verification/Batch01Consumer.lean
```

[Upstream pins](workflow/baseline.json) · [Metadata v4](metadata/manifest.json) · [Qatlib](https://github.com/quantum-atlas-ai/qatlib)
