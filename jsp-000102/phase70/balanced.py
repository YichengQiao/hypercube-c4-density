"""Decide all remaining pointed 52+247 mask-quota orbits."""
import argparse
from collections import Counter
import gzip
import json
from pathlib import Path
import resource
import subprocess
import tempfile

from near.near import inputs, cpu, encode, cnf, sha, check_witness, J

D = Path(__file__).resolve().parent


def verify(edges, holes, quota):
    assert len(edges) == 299
    graph = {tuple(e) for e in edges}
    assert len(graph) == len(edges)
    for x,y in graph:
        assert 0 <= x < y < 128 and (x ^ y).bit_count() == 1
    counts = Counter(x ^ y for x,y in graph)
    assert [counts[1 << d] for d in range(7)] == quota + [52]
    assert holes == sum(1 << x for x in range(64) if (x,x+64) not in graph)
    squares = Counter()
    for x in range(128):
        for a in range(7):
            for b in range(a):
                y,z = x ^ (1 << a),x ^ (1 << b)
                if min(y,z) < x:
                    continue
                w = y ^ z ^ x
                squares[len({(x,y),(x,z),(y,w),(z,w)} & graph)] += 1
    assert sum(squares.values()) == 672 and squares[4] == 0
    return squares[0] + squares[2]


def run(record):
    start = cpu()
    data = inputs(balanced=True)
    dest = D/'balanced.json.gz'
    if record:
        from pysat.solvers import Solver
    else:
        prior = json.loads(gzip.decompress(dest.read_bytes()))['checked']
    with tempfile.TemporaryDirectory() as tmp:
        w = Path(tmp)
        subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',w/'check'],check=True,capture_output=True)
        for i,r in enumerate(data['charts']):
            h = int(r['holes'],16)
            q = r['q']
            n,c = encode(h,q)
            raw = cnf(n,c)
            r['sha256'] = sha(raw)
            if record:
                for name in ('cadical195','glucose4'):
                    with Solver(name=name,bootstrap_with=c,with_proof=True) as solver:
                        solver.conf_budget(55000)
                        ans = solver.solve_limited()
                        if ans is None:
                            continue
                        proof = (check_witness(set(solver.get_model()),h,q) if ans
                                 else '\n'.join(solver.get_proof())+'\n')
                        break
                assert ans is not None, i
            else:
                old = prior['charts'][i]
                ans,proof = old['sat'],old['evidence']
            r.update(sat=ans,evidence=proof)
            if ans:
                r['even'] = verify(proof,h,q)
                sites = {x for x in range(64) if h >> x & 1}
                r['periods'] = [t for t in range(1,64) if {x^t for x in sites} == sites]
                print(i,q,r['holes'],r['even'],r['periods'])
            else:
                (w/'f').write_bytes(raw)
                (w/'p').write_text(proof)
                rv = subprocess.run([w/'check','f','p','-C'],cwd=w,check=True,capture_output=True)
                assert b's VERIFIED' in rv.stdout
    good = [r for r in data['charts'] if r['sat']]
    print('feasible charts and spectra',len(good),len({tuple(r['q']) for r in good}))
    elapsed = dict(cpu_s=round(cpu()-start,3),peak_kib=max(resource.getrusage(k).ru_maxrss
                   for k in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN)))
    if record:
        dest.write_bytes(gzip.compress(json.dumps(dict(checked=data,**elapsed),separators=(',',':')).encode(),mtime=0))
    else:
        assert data == prior
    print(elapsed)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--record',action='store_true')
    run(p.parse_args().record)
