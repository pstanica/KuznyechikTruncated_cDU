#!/usr/bin/env python3
"""Analyze a completed, fully enumerated categorical frequency table.
No sampling or encryption is performed. CSV columns: category,count.
"""
import argparse, csv, hashlib, json, math, platform, sys
from pathlib import Path
import scipy
from scipy.stats import binom, binomtest, chi2


def analyze(path, n_expected, categories, selected, family_size):
    raw = path.read_bytes()
    counts = {}
    with path.open(newline='') as f:
        reader = csv.DictReader(f)
        if reader.fieldnames != ['category', 'count']:
            raise ValueError('Expected CSV header category,count')
        for row in reader:
            k, v = int(row['category']), int(row['count'])
            if k in counts or v < 0:
                raise ValueError('Duplicate category or negative count')
            counts[k] = v
    if set(counts) != set(range(categories)):
        raise ValueError('All category indices, including zero counts, must be supplied')
    n = sum(counts.values())
    if n != n_expected or n < 2:
        raise ValueError(f'Unexpected total: {n}; expected {n_expected}')
    m = categories
    mu = n / m
    t = math.fsum((v-mu)**2/mu for v in counts.values())
    g = 2*math.fsum(v*math.log(v/mu) for v in counts.values() if v)
    energy = sum(v*(v-1) for v in counts.values())/(n*(n-1))-1/m
    check = (t-(m-1))/(m*(n-1))
    if not math.isclose(energy,check,rel_tol=1e-9,abs_tol=1e-15):
        raise ArithmeticError('Energy identity failed')
    result = dict(n=n,categories=m,reference_probability=1/m,expected_count=mu,
                  pearson=t,g=g,energy=energy,
                  pearson_asymptotic_p=float(chi2.sf(t,m-1)) if mu>=5 else None,
                  g_asymptotic_p=float(chi2.sf(g,m-1)) if mu>=5 else None)
    if selected is not None:
        k=counts[selected]; p=float(binom.sf(k-1,n,1/m))
        ci=binomtest(k,n).proportion_ci(confidence_level=.95,method='exact')
        result['selected_category']=dict(category=selected,count=k,estimate=k/n,
            ratio=k/mu,upper_tail=p,bonferroni_p=min(1,p*family_size),
            family_size=family_size,ci95=[float(ci.low),float(ci.high)],
            ratio_ci95=[float(ci.low*m),float(ci.high*m)])
    return dict(input_sha256=hashlib.sha256(raw).hexdigest(),
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                python=sys.version, platform=platform.platform(),scipy=scipy.__version__,statistics=result)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('counts',type=Path); p.add_argument('--expected-n',type=int,required=True)
    p.add_argument('--categories',type=int,required=True); p.add_argument('--selected',type=int)
    p.add_argument('--family-size',type=int); p.add_argument('--output',type=Path,required=True)
    a=p.parse_args()
    if a.categories<2 or a.expected_n<2: p.error('Need at least two categories and observations')
    if a.selected is not None and (not 0<=a.selected<a.categories or a.family_size is None or a.family_size<1):
        p.error('Selected category requires valid index and explicit positive family size')
    if a.selected is None and a.family_size is not None: p.error('Family size requires a selected category')
    result=analyze(a.counts,a.expected_n,a.categories,a.selected,a.family_size)
    with a.output.open('x') as f: json.dump(result,f,indent=2,allow_nan=False); f.write('\n')
    print(json.dumps(result,indent=2,allow_nan=False))
if __name__=='__main__': main()
