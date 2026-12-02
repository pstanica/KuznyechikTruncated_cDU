#!/usr/bin/env python3
"""Synthetic multiprocessing validation; no cipher or research data used."""
import argparse
import hashlib
import json
import multiprocessing as mp
import os
import platform
import random
import sys
from pathlib import Path
from collections import Counter

SEED = 20261202
N = 100003
CHUNK = 4096
BINS = 256

def require(ok, message):
    if not ok:
        raise AssertionError(message)
    print('PASS:', message, flush=True)

def task_seed(master, task_id):
    return int.from_bytes(hashlib.sha256(
        f'synthetic-validation-v1:{master}:{task_id}'.encode()
    ).digest(), 'big')

def worker(task):
    task_id, start, stop, master = task
    rng = random.Random(task_seed(master, task_id))
    counts = [0] * BINS
    for _ in range(start, stop):
        counts[rng.randrange(BINS)] += 1
    return task_id, start, stop, counts

def aggregate(results, tasks):
    expected = {t[0]: (t[1], t[2]) for t in tasks}
    seen = set()
    total = [0] * BINS
    for i, start, stop, counts in results:
        if i in seen or expected.get(i) != (start, stop):
            raise AssertionError('Duplicate or unexpected task')
        if len(counts) != BINS or min(counts) < 0 or sum(counts) != stop-start:
            raise AssertionError('Invalid task counts')
        seen.add(i)
        total = [a+b for a,b in zip(total, counts)]
    if seen != set(expected):
        raise AssertionError('Missing task')
    return total

def failing_worker(task):
    raise RuntimeError('intentional synthetic worker failure')

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers', type=int, default=4)
    args = parser.parse_args()
    if args.workers < 2:
        parser.error('--workers must be at least 2')
    tasks = [(i,s,min(s+CHUNK,N),SEED) for i,s in enumerate(range(0,N,CHUNK))]
    print(json.dumps({'python':sys.version,'platform':platform.platform(),
          'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
          'master_seed':SEED,'observations':N,'chunk_size':CHUNK,
          'logical_tasks':len(tasks),'start_method':'spawn'}, indent=2))
    require(tasks[0][1]==0 and tasks[-1][2]==N and all(a[2]==b[1] for a,b in zip(tasks,tasks[1:])), 'Exact disjoint partition including remainder')
    require(len({task_seed(SEED,t[0]) for t in tasks})==len(tasks), 'Distinct logical-task seeds')
    serial_results = list(map(worker,tasks))
    serial = aggregate(serial_results,tasks)
    require(sum(serial)==N,'Serial count conservation')
    ctx=mp.get_context('spawn')
    for w in sorted({1,2,args.workers}):
        with ctx.Pool(w) as pool:
            result=aggregate(pool.imap_unordered(worker,tasks),tasks)
        require(result==serial,f'Spawn pool with {w} workers agrees exactly with serial histogram')
    with ctx.Pool(2) as pool:
        result=aggregate(pool.imap_unordered(worker,reversed(tasks)),tasks)
    require(result==serial,'Reversed scheduling preserves histogram')
    for label, malformed in [('missing task',serial_results[:-1]),('duplicate task',serial_results+[serial_results[0]])]:
        try:
            aggregate(malformed,tasks)
        except AssertionError:
            print('PASS: detected',label)
        else:
            raise AssertionError('Did not detect '+label)
    try:
        with ctx.Pool(2) as pool:
            pool.map(failing_worker,[tasks[0]])
    except RuntimeError as e:
        require(str(e)=='intentional synthetic worker failure','Worker exception propagated')
    else:
        raise AssertionError('Worker failure was swallowed')
    print('Histogram SHA256:',hashlib.sha256(json.dumps(serial,separators=(',',':')).encode()).hexdigest())
    print('ALL MULTIPROCESSING VALIDATION TESTS PASSED')

if __name__=='__main__':
    mp.freeze_support()
    main()
