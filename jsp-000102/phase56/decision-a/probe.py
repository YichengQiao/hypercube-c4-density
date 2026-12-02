"""Fixed-budget solver probes. Only checked physical witnesses establish SAT."""
import argparse
import gzip
import hashlib
import json
import os
import sys
import time
from pathlib import Path
from threading import Timer
import model

HERE=model.HERE
try:
    from pysat.solvers import Glucose4, Minisat22
except ImportError:
    if os.name=='nt':sys.path.insert(0,str(HERE.parents[2]/'proof/.deps'))
    from pysat.solvers import Glucose4, Minisat22

def peak_rss_bytes():
    if os.name!='nt':
        import resource
        return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*(1 if sys.platform=='darwin' else 1024)
    import ctypes
    from ctypes import wintypes
    class Counters(ctypes.Structure):
        _fields_=[('cb',wintypes.DWORD),('faults',wintypes.DWORD)]+[(field,ctypes.c_size_t) for field in
            ('peak_working_set','working_set','peak_paged','paged','peak_nonpaged','nonpaged','pagefile','peak_pagefile')]
    c=Counters();c.cb=ctypes.sizeof(c)
    handle=ctypes.windll.kernel32.GetCurrentProcess
    handle.restype=wintypes.HANDLE
    query=ctypes.windll.psapi.GetProcessMemoryInfo
    query.argtypes=[wintypes.HANDLE,ctypes.POINTER(Counters),wintypes.DWORD]
    if not query(handle(),ctypes.byref(c),c.cb):raise ctypes.WinError()
    return c.peak_working_set

def run(kind,budget,seconds):
    started=time.process_time();began=time.monotonic()
    if kind=='compact':
        payload=gzip.decompress((HERE/'type-a.cnf.gz').read_bytes());engine=Glucose4
    elif kind=='parity43':
        import parity_overlay
        payload,_,_=parity_overlay.produce();engine=Minisat22
    else:
        payload,*_=model.overlay();engine=Minisat22
    digest=hashlib.sha256(payload).hexdigest();meta=json.loads((HERE/'models.json').read_bytes())
    expected=json.loads((HERE/'parity-overlay.json').read_bytes())['checked']['sha256'] if kind=='parity43' else meta['compact_sha256' if kind=='compact' else 'overlay_sha256']
    assert digest==expected
    wall=time.monotonic();t=time.process_time();engine_name=engine.__name__
    with engine() as solver:
        for line in payload.splitlines()[1:]:
            row=list(map(int,line.split()));assert row.pop()==0
            solver.add_clause(row)
        conf_before=solver.accum_stats()
        solver.conf_budget(budget)
        timer=Timer(seconds,solver.interrupt)
        solve_t=time.process_time();solve_w=time.monotonic();timer.start()
        try:ans=solver.solve_limited(expect_interrupt=True)
        finally:timer.cancel();timer.join()
        result=dict(model=kind,solver=engine_name,sha256=digest,requested_conflicts=budget,
                    wall_limit_for_search_s=seconds,answer={True:'SAT',False:'solver UNSAT without certificate',None:'UNKNOWN'}[ans],
                    search_cpu_s=round(time.process_time()-solve_t,4),search_wall_s=round(time.monotonic()-solve_w,4),
                    stats=solver.accum_stats(),before_search=conf_before)
        if ans:
            es,cols,faces=model.cube(8);chosen={i for i in solver.get_model() if 1<=i<=1024}
            table=[list(es[i-1]) for i in sorted(chosen)]
            assert len(table)==683 and all(not set(f)<=chosen for f in faces)
            assert [len(set(v)&chosen) for v in cols]==list(model.PROFILE)
            target=HERE/'A-683.edges';target.write_text(''.join(f'{a} {b}\n' for a,b in table))
            result['physical_edge_list']=target.name
    result.update(total_cpu_s=round(time.process_time()-started,4),total_wall_s=round(time.monotonic()-began,4),
                  raw_dimacs_bytes=len(payload),max_resident_bytes=peak_rss_bytes(),full_type_A_branches_certified_unsat=0)
    return result

def main():
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true')
    p.add_argument('--model',choices=('both','compact','phase43','parity43'),default='both')
    p.add_argument('--output',type=Path)
    p.add_argument('--budget',type=int,default=8000);p.add_argument('--seconds',type=float,default=6)
    a=p.parse_args();types=('compact','phase43') if a.model=='both' else (a.model,)
    data=[]
    for kind in types:
        row=run(kind,a.budget,a.seconds);data.append(row);print(json.dumps(row),flush=True)
    if a.record:(HERE/'probes.json').write_text(json.dumps(data,indent=1)+'\n')
    if a.output:a.output.write_text(json.dumps(data,indent=1)+'\n')
if __name__=='__main__':main()
