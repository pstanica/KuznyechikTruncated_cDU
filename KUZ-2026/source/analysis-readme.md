# Completed-table analysis

The analyzer accepts a uniform-reference categorical table with columns `category,count`, contiguous indices 0 through M-1, and every category represented. It performs no cipher sampling. Python with SciPy is required.

From KUZ-2026, reproduce the existing synthetic integration result with:

```sh
sage -python source/analyze-counts.py validation/results/counts.csv --expected-n 100003 --categories 256 --selected 0 --family-size 1 --output synthetic-analysis.json
```

This is an optional reproduction example, not a new validation requirement. The analyzer refuses to overwrite the output or accept incomplete tables. The family size must come from the committed design, not the observed counts. The output includes source and input fingerprints. The existing SHA256SUMS describes the original validation baseline; this addition has a separate checksum manifest.
