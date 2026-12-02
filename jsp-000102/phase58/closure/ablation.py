"""Complete the two-by-two design on the same eight stage-58 test indices."""
from collections import Counter
from pathlib import Path
import argparse
import json
import resource
import subprocess
import tempfile
import time

from check import HERE,BUDGET,sha,inputs,physical,solve,verify,usage


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--discover',action='store_true')
    ap.add_argument('--receipt',type=Path)
    args=ap.parse_args()
    seeds=inputs();book=HERE/'ablation-cases.json'
    previous={(r['row'],r['mode']):r for r in json.loads(book.read_bytes())['cases']} if not args.discover else {}
    rows=[];origin=time.monotonic();cpu=usage()
    with tempfile.TemporaryDirectory(prefix='stage58-one-change-') as name:
        t=Path(name);checker=t/'checker'
        src=physical.PROJECT/'proof/q6_recheck/drat-trim.c'
        subprocess.run(['gcc','-O2','-std=gnu99',str(src),'-o',str(checker)],check=True,capture_output=True)
        for mode,spins,rootset in [('raw_corners',False,'empties'),('spin_endpoints',True,'endpoints')]:
            for entry in seeds:
                idx=entry['row'];c,geom=physical.make(idx,None,spins=spins,roots_mode=rootset)
                raw=(f'p cnf {c.n} {len(c.cl)}\n'+''.join(' '.join(map(str,row))+' 0\n' for row in c.cl)).encode()
                fixed=dict(row=idx,mode=mode,cnf_sha256=sha(raw),geometry=geom,variables=c.n,clauses=len(c.cl))
                if args.discover:
                    e=fixed|solve(entry,mode,c,raw,t)
                else:
                    e=previous[(idx,mode)]
                    assert all(e[k]==v for k,v in fixed.items())
                verified=verify(idx,entry,mode,e,c,raw,t,checker)
                if args.discover:e['checked']=verified
                else:assert e['checked']==verified
                rows.append(e)
                print(mode,idx,e['status'],e['conflicts'],verified['count'] if isinstance(verified,dict) else verified,flush=True)
    if args.discover:book.write_text(json.dumps(dict(budget=BUDGET,cases=rows),separators=(',',':'))+'\n')
    summary=dict(case_sha256=sha(book.read_bytes()),status_counts={mode:dict(Counter(r['status'] for r in rows if r['mode']==mode))
            for mode in ('raw_corners','spin_endpoints')},cpu_seconds=round(usage()-cpu,4),
            wall_seconds=round(time.monotonic()-origin,4),max_rss_kib=max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
            resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss))
    if args.receipt:args.receipt.write_text(json.dumps(summary,indent=2)+'\n')
    print(summary)


if __name__=='__main__':main()
