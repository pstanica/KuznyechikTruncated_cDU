"""Reconstructed from the inline statistical validation program.
Run using sage -python Validate_Kuz_Statistics.py.
"""
import math
import numpy as np
from scipy.stats import binom, binomtest, chisquare, power_divergence
from statsmodels.stats.multitest import multipletests


def require(condition, description):
    if not condition:
        raise AssertionError(description)
    print(f"PASS: {description}")


def test_binomial():
    print("\n=== EXACT BINOMIAL TEST ===")
    n, m, k = 5_000_000, 65_280, 130
    p0 = 1.0/m
    result = binomtest(k, n, p0, alternative="greater")
    tail = binom.sf(k-1, n, p0)
    require(math.isclose(result.pvalue, tail, rel_tol=1e-10), "Independent binomial calculations agree")
    ci = binomtest(k, n).proportion_ci(confidence_level=0.95, method="exact")
    print(f"Sample size:       {n:,}")
    print(f"Observed count:    {k}")
    print(f"Expected count:    {n*p0:.8f}")
    print(f"Reference p:       {p0:.12e}")
    print(f"Estimated p:       {k/n:.12e}")
    print(f"Multiplicative:    {k/(n*p0):.8f}")
    print(f"One-sided p-value: {tail:.12e}")
    print(f"95% exact CI:      [{ci.low:.12e}, {ci.high:.12e}]")
    print(f"Bias-ratio CI:     [{ci.low/p0:.6f}, {ci.high/p0:.6f}]")


def test_multiplicity():
    print("\n=== MULTIPLE TESTING ===")
    pvalues = np.array([0.00001, 0.001, 0.02, 0.04, 0.20])
    _, corrected = multipletests(pvalues, alpha=0.05, method="bonferroni")[:2]
    manual = np.minimum(1.0, len(pvalues)*pvalues)
    require(np.allclose(corrected, manual), "Bonferroni correction")
    _, holm = multipletests(pvalues, alpha=0.05, method="holm")[:2]
    require(np.all(holm <= corrected+1e-15), "Holm correction bounded by Bonferroni")
    print("Raw p-values: ", pvalues)
    print("Bonferroni:   ", corrected)
    print("Holm:         ", holm)


def test_global_statistics():
    print("\n=== GLOBAL STATISTICS ===")
    counts = np.array([80,100,120,100])
    expected = counts.sum()/len(counts)
    pearson = np.sum((counts-expected)**2/expected)
    scipy_pearson = chisquare(counts)
    require(math.isclose(pearson, scipy_pearson.statistic), "Pearson statistic")
    positive = counts>0
    g = 2*np.sum(counts[positive]*np.log(counts[positive]/expected))
    scipy_g = power_divergence(counts, lambda_=0)
    require(math.isclose(g, scipy_g.statistic), "Likelihood-ratio G-statistic")
    print("Counts:        ", counts)
    print("Pearson:       ", scipy_pearson)
    print("G-statistic:   ", scipy_g)


def unbiased_energy(counts):
    counts = np.asarray(counts, dtype=np.int64)
    n, m = int(counts.sum()), len(counts)
    if n<2:
        raise ValueError("At least two observations required")
    return sum(int(k)*(int(k)-1) for k in counts)/(n*(n-1))-1/m


def test_energy():
    print("\n=== COMPLETE-TABLE ENERGY ===")
    rng = np.random.default_rng(20261202)
    probabilities = np.array([0.10,0.20,0.30,0.40])
    m = len(probabilities)
    exact = np.sum((probabilities-1/m)**2)
    repetitions, n = 2000, 10000
    estimates = np.array([unbiased_energy(rng.multinomial(n, probabilities)) for _ in range(repetitions)])
    mean = estimates.mean()
    se = estimates.std(ddof=1)/np.sqrt(repetitions)
    require(abs(mean-exact)<=5*se, "Unbiased energy estimator")
    print(f"Exact energy:       {exact:.10f}")
    print(f"Estimated energy:   {mean:.10f}")
    print(f"Standard error:     {se:.10f}")
    uniform = np.full(m, 1/m)
    estimates = np.array([unbiased_energy(rng.multinomial(n, uniform)) for _ in range(repetitions)])
    mean = estimates.mean()
    se = estimates.std(ddof=1)/np.sqrt(repetitions)
    require(abs(mean)<=5*se, "Energy estimator under uniformity")
    print(f"Uniform energy:     {mean:.10e}")
    print(f"Standard error:     {se:.10e}")


def main():
    print("STATISTICAL VALIDATION")
    test_binomial()
    test_multiplicity()
    test_global_statistics()
    test_energy()
    print("\nALL STATISTICAL TESTS PASSED")


if __name__ == "__main__":
    main()
