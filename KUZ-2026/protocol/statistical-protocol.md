# Statistical protocol — proposed, not an executed experiment

This document governs the analysis of new categorical frequency data for the planned AAECC submission. It is not a claim that a sampling driver has been validated or that new cipher measurements exist.

## Before collecting data

Commit a run-specific record with a unique ID, scientific question, construction, actual round count, key identifier (and public experimental key where appropriate), sampling seed, logical task partition, fixed retained sample size, category definition and ordering, reference distribution, primary statistic, direction, significance level and full hypothesis family. Record source commit and hashes. Distinguish pilot data from confirmation; never reuse pilot data as independent confirmation. Do not stop on significance. Any change to the design requires a new record and an explicit explanation.

## Analysis of a completed uniform-reference table

Require every category, including zero counts, and verify that the sum equals the declared retained count. For a preselected category use the exact upper binomial tail under the point null p=1/M, where M is the declared category count. Report estimate, ratio to reference and individual 95% Clopper–Pearson interval. If multiple hypotheses are tested, apply the declared family correction (Bonferroni in the supplied analyzer). Individual intervals are not simultaneous or selection-adjusted. A random-permutation ensemble reference is not automatically an exact unconditional binomial model for a fixed randomly drawn permutation.

Report Pearson and G statistics as secondary summaries. Their chi-square reference probabilities are asymptotic, and are omitted by the analyzer when the expected count per category is below five; that threshold alone does not guarantee calibration. Report the unbiased collision-based squared distance from uniformity, including negative estimates. It is an affine transformation of Pearson's statistic and is not independent evidence. No normality tests, data-selected Fisher combinations or adaptive thresholds are used.

## Reporting and provenance

Keep the complete counts, execution log, source fingerprints, design record and analysis JSON together. Never overwrite a prior run. Record attempted and retained observations separately. A failed or incomplete run is not a completed experiment. Report non-replications as well as replications, and limit claims to the tested construction and keys. Historical screened observations remain exploratory. The existing validation package tests component correctness and synthetic integration only.
