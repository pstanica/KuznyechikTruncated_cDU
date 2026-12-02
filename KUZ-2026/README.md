# KUZ-2026

Companion computational validation records for the planned AAECC manuscript **Algebraic structure and extended differential cryptanalysis of Kuznyechik**.

## Scope and status (2 December 2026)

This directory records deterministic encryption checks, independent statistical checks and synthetic multiprocessing/integration tests. It does not contain a new full-round empirical study or independent replication of the historical count-130 observation. Historical source and exploratory outputs remain outside this directory in the parent repository. The manuscript is not included at this stage.

## Directory layout

- `validation/programs/`: six reference and validation Python files. Python module filenames retain underscores for existing imports.
- `validation/logs/`: supplied validation logs; local absolute account paths are redacted for public release. The four-worker integration log is partial.
- `validation/results/`: one shared frequency table, the eight-worker report and the four-worker report. Both runs produced byte-identical CSV files.
- `source/`, `protocol/`, `experiments/local/`, `experiments/hpc/`, `results/`: reserved for later work, not completed results.
- `experiment-register.csv`: records the validation executions and their scope.
- `SHA256SUMS`: fingerprints of the distributed files, not of the original unredacted logs.

## Validation programs

| File | Scope |
| --- | --- |
| `Multiproc_cDU_Enhanced_Kuznyechik_R9_validated.py` | Historical standard-cipher reference, copied unchanged; its round-count interface is hard-coded to nine and it is not a validated experimental driver. |
| `Validate_Kuznyechik.py` | S-box, field arithmetic, linear layers, RFC ciphertext and diagnostic round-count check. Reconstructed from inline code, not the original local file. |
| `Validate_Kuz_Statistics.py` | Binomial and multiplicity checks, Pearson and G statistics, synthetic energy checks. Reconstructed from inline code, not the original local file. |
| `Validate_Kuz_Rounds.py` | Independent round-prefix and known-whitening consistency tests. |
| `Validate_Multiprocessing.py` | Deterministic synthetic workload and parallel aggregation. |
| `Validate_Integration.py` | Synthetic pipeline, statistics, CSV and JSON reporting. |

The standalone multiprocessing log was not supplied as a file; the matching fingerprint was reported in conversation and is recorded in the integration reports. No fabricated log is included. The reconstructed scripts are equivalent in intended tests to the inline originals but are not claimed to be byte-identical.

## Reproducing validation checks

SageMath with NumPy, SciPy and statsmodels is required for all checks collectively. If necessary, install the dependencies into the Sage environment with `sage -pip install numpy scipy statsmodels`.

Run from the repository root's `KUZ-2026/validation/programs` directory:

```sh
sage -python Validate_Kuznyechik.py
sage -python Validate_Kuz_Statistics.py
sage -python Validate_Kuz_Rounds.py
sage -python Validate_Multiprocessing.py
sage -python Validate_Integration.py --workers 8 --output ../rerun-8
```

The first diagnostic intentionally reports `FAIL: Round-count argument is ignored.` for the unchanged reference source. The subsequent round-prefix validation is separate. The integration program requires a fresh output directory. The integration CSV fingerprint is `b47cea5545089612e0616a4a2fdae3b130f98431260112dd8c9f89ae0c2c3499` and the histogram fingerprint is `8d4e5e3c15d41a36378cb467255ef394cd38dad17fb67617b787cea031bdbc7c`.

## Provenance conventions

Keep the master key separate from the sampling seed, requested rounds separate from executed rounds, and exploratory data separate from confirmation. Record source fingerprints, software versions, execution identifiers and sample accounting. Do not overwrite earlier records. Reserved directories are not evidence that an experiment has been performed.

Verify distributed checksums from this directory with `sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS.
