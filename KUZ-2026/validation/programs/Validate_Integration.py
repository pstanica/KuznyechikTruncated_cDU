#!/usr/bin/env python3
"""Synthetic pipeline integration test; no cipher differential sampling."""
import argparse
import csv
import hashlib
import json
import math
import multiprocessing as mp
import platform
import sys
from pathlib import Path
from datetime import datetime, timezone

import Validate_Multiprocessing as vm


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def require(ok, message):
    if not ok:
        raise AssertionError(message)
    print('PASS:', message, flush=True)


def analyze(counts):
    from scipy.stats import binom, binomtest, chisquare, power_divergence
    n, m = sum(counts), len(counts)
    p = 1/m
    k = counts[0]  # fixed synthetic category, not selected from data
    ci = binomtest(k, n).proportion_ci(method='exact')
    tail = float(binom.sf(k-1, n, p))
    require(math.isclose(tail, binomtest(k,n,p,alternative='greater').pvalue, rel_tol=1e-10), 'Binomial implementations agree')
    pearson = float(chisquare(counts).statistic)
    g = float(power_divergence(counts, lambda_=0).statistic)
    require(math.isclose(pearson, sum((x-n/m)**2/(n/m) for x in counts), rel_tol=1e-12), 'Pearson agrees with direct formula')
    require(math.isclose(g, 2*sum(x*math.log(x/(n/m)) for x in counts if x), rel_tol=1e-12), 'G agrees with direct formula')
    energy = sum(x*(x-1) for x in counts)/(n*(n-1))-p
    require(math.isclose(energy,(pearson-(m-1))/(m*(n-1)),abs_tol=1e-15), 'Energy agrees with Pearson identity')
    return dict(n=n,categories=m,category=0,count=k,reference_probability=p,estimate=k/n,ratio=k/(n*p),upper_tail=tail,ci95=[float(ci.low),float(ci.high)],pearson=pearson,g=g,energy=energy)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers',type=int,default=4)
    parser.add_argument('--output',type=Path,default=Path('integration_validation_results'))
    args=parser.parse_args()
    if args.workers<1: parser.error('workers must be positive')
    import scipy
    import numpy
    tasks=[(i,s,min(s+vm.CHUNK,vm.N),vm.SEED) for i,s in enumerate(range(0,vm.N,vm.CHUNK))]
    serial=vm.aggregate(map(vm.worker,tasks),tasks)
    ctx=mp.get_context('spawn')
    for w in sorted({1,2,args.workers}):
        with ctx.Pool(w) as pool:
            parallel=vm.aggregate(pool.imap_unordered(vm.worker,tasks),tasks)
        require(parallel==serial,f'{w} workers match serial counts')
    require(sum(serial)==vm.N,'Exact observation accounting')
    fingerprint=hashlib.sha256(json.dumps(serial,separators=(',',':')).encode()).hexdigest()
    require(fingerprint=='8d4e5e3c15d41a36378cb467255ef394cd38dad17fb67617b787cea031bdbc7c','Matches previously validated synthetic histogram')
    stats=analyze(serial)
    args.output.mkdir(parents=True,exist_ok=False)
    csvpath=args.output/'counts.csv'
    with csvpath.open('w',newline='') as f:
        writer=csv.writer(f);writer.writerow(['category','count']);writer.writerows(enumerate(serial))
    with csvpath.open(newline='') as f:
        rows=list(csv.DictReader(f))
    require([int(r['category']) for r in rows]==list(range(vm.BINS)),'CSV category indexing')
    require([int(r['count']) for r in rows]==serial,'CSV round trip preserves all counts')
    report=dict(purpose='synthetic validation only',utc=datetime.now(timezone.utc).isoformat(),python=sys.version,platform=platform.platform(),numpy=numpy.__version__,scipy=scipy.__version__,source_sha256=digest(__file__),dependency_sha256=digest(vm.__file__),master_seed=vm.SEED,chunk_size=vm.CHUNK,logical_tasks=len(tasks),workers=args.workers,start_method='spawn',histogram_sha256=fingerprint,csv_sha256=digest(csvpath),statistics=stats)
    path=args.output/'report.json'
    path.write_text(json.dumps(report,indent=2,allow_nan=False)+'\n')
    require(json.loads(path.read_text())==report,'JSON round trip preserves report')
    print(json.dumps(report,indent=2))
    print('ALL SYNTHETIC INTEGRATION TESTS PASSED')

if __name__=='__main__':
    mp.freeze_support()
    main()
