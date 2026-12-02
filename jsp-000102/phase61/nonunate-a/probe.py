"""Single-worker short search on the hash-checked full A formula."""
import argparse
import json
import time
from threading import Timer
from check import Glucose4, dimacs_clauses, physical
from encode import HERE, make


def run(seconds, record):
    raw,meta=make()
    begin=time.process_time();wall=time.perf_counter()
    with Glucose4(bootstrap_with=dimacs_clauses(raw)) as s:
        timer=Timer(seconds,s.interrupt)
        timer.daemon=True
        timer.start()
        try:
            answer=s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        status={True:'SAT',False:'UNSAT-without-proof',None:'UNKNOWN'}[answer]
        output=dict(solver="Glucose4",cpu=round(time.process_time()-begin,4),
                    elapsed=round(time.perf_counter()-wall,4),timeout_seconds=seconds,status=status,
                    dimacs_sha256=meta["dimacs_sha256"],statistics=s.accum_stats())
        if answer:
            from itertools import combinations
            chosen=set(s.get_model())
            G={e for number,e in enumerate(physical(8),1) if number in chosen}
            assert [sum((x^y)==1<<i for x,y in G) for i in range(8)]==meta["profile"]
            assert all(not {(x,x|a),(x,x|b),(x|a,x|a|b),(x|b,x|a|b)}<=G
                       for i,j in combinations(range(8),2) for a,b in [(1<<i,1<<j)] for x in range(256) if not x&(a|b))
            output["edges"]=sorted(G)
    if record:(HERE/'probe.json').write_text(json.dumps(output,indent=2)+'\n')
    print(json.dumps(output))


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--seconds',type=float,default=4)
    p.add_argument('--record',action='store_true')
    a=p.parse_args();run(a.seconds,a.record)
