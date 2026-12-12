# Quantum Circuits

An independent Lean 4 library for gate synthesis, wiring, and verified circuit transformations.

The wire-permutation concept exercises the pinned Qatlib interfaces. The
[paper index](metadata/papers.json) links each formalized paper to its source
claims, verified declarations, and remaining proof obligations.

## Paper intake

The [intake](workflow/intake.json) assigns 830 works to 104 paper batches.
Batch 105 checks the completed inventory. Field and paper ordinals follow
the original corpus. The first two batches cover 酉门综合、线性可逆及相位电路优化 (A21), entries 1–16.
The [source roster](workflow/batch-roster.json) records the reading order,
versioned originals, SHA-256 digests, and initial proof targets.

Use the [repository issues](https://github.com/Agony5757/QatlibQuantumCircuits/issues) for the full plan,
active batch, and verification receipts.

```bash
python3 -B scripts/fetch_papers.py --check
python3 -B scripts/fetch_papers.py --list --latest
python3 -m venv .venv
. .venv/bin/activate
python -m pip install 'qatlas-cli==0.34.0'
python -B scripts/fetch_papers.py --download paper-cache --latest
```

Use `--batch N` to select a particular batch. The downloader tries QAtlas first and can read the same version from its fixed
arXiv PDF URL. Each successful download must match the recorded SHA-256. Raw PDFs
belong in the local cache. The source receipts are kept in
[`workflow/source-receipts/`](workflow/source-receipts/).

## Verification

Lean 4.35.0 and the Qatlib revision are recorded in
[`workflow/baseline.json`](workflow/baseline.json). The read-only GitHub Actions
workflow builds the library, audits its axiom closure, evaluates the ordinary
consumer and compares generated Metadata v4. The source and proof checks run
independently.
