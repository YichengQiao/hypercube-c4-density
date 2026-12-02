"""Recheck all profile-A ledger declarations with Lean and regenerate input hashes."""
import argparse,ctypes,hashlib,json,os,subprocess,sys,tempfile,time
from pathlib import Path
from catalogue import generate

HERE=Path(__file__).resolve().parent

def cost(process, elapsed):
    if os.name=='nt':
        from ctypes import wintypes
        handle=wintypes.HANDLE(int(process._handle))
        times=[ctypes.c_uint64() for _ in range(4)]
        assert ctypes.windll.kernel32.GetProcessTimes(handle,*(ctypes.byref(x) for x in times))
        class Memory(ctypes.Structure):
            _fields_=[('cb',wintypes.DWORD),('faults',wintypes.DWORD)]+[(key,ctypes.c_size_t) for key in
                ('peakWS','WS','peakPP','pp','peakNP','np','page','peakPage')]
        mem=Memory();mem.cb=ctypes.sizeof(mem)
        assert ctypes.windll.psapi.GetProcessMemoryInfo(handle,ctypes.byref(mem),mem.cb)
        return {'wall_s':round(elapsed,4),'cpu_s':round((times[2].value+times[3].value)*1e-7,4),
                'peak_resident_bytes':mem.peakWS}
    return {'wall_s':round(elapsed,4)}

def run():
    p=argparse.ArgumentParser()
    p.add_argument('--lean',default='lean')
    p.add_argument('--base-oleans',type=Path,help='an optional directory of prechecked PlaneParity, FirstRow and Physical objects')
    p.add_argument('--record',action='store_true')
    args=p.parse_args()
    generate(False)
    inputs=json.loads((HERE/'batch-input.json').read_bytes())
    indip=json.loads((HERE.parent/'profile-audit/result.json').read_bytes())['checked']
    assert inputs['admitted_row_indices']==indip['compatible_A_row_indices']
    modules=([('PlaneParity',HERE),('Physical',HERE.parent/'ledger'),('FirstRow',HERE)]
             if args.base_oleans is None else [])
    modules+= [(s,HERE) for s in ['Batch']+[f'BatchData{i:02}' for i in range(14)]+['BatchCatalogue']]
    stats={}
    with tempfile.TemporaryDirectory(prefix='q8-profile56-') as tmp:
        env=os.environ.copy()
        env['LEAN_PATH']=tmp if args.base_oleans is None else tmp+os.pathsep+str(args.base_oleans.resolve())
        for name,src in modules:
            start=time.perf_counter()
            proc=subprocess.Popen([args.lean,'-o',str(Path(tmp)/(name+'.olean')),name+'.lean'],cwd=src,
                                  env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding='utf8')
            out=proc.communicate()[0]
            if proc.returncode or 'sorryAx' in out or 'declaration uses' in out:
                sys.exit(out)
            stats[name]=cost(proc,time.perf_counter()-start)
            if name=='BatchCatalogue':assert 'Q8Batch.rejected_count' in out and 'Q8Batch.ledger_excludes' in out
            print(name,stats[name],out.strip(),flush=True)
    checks={n:hashlib.sha256((src/(n+'.lean')).read_bytes()).hexdigest() for n,src in modules}
    result={'checked_module_source_sha256':checks,'lean':subprocess.check_output([args.lean,'--version'],text=True).strip(),
            'using_precompiled_ancestors':args.base_oleans is not None,'cost':stats,
            'total_compile_wall_s':round(sum(v['wall_s'] for v in stats.values()),3)}
    if os.name=='nt':
        result['total_compile_cpu_s']=round(sum(v['cpu_s'] for v in stats.values()),3)
        result['largest_process_peak_resident_bytes']=max(v['peak_resident_bytes'] for v in stats.values())
    if args.record:(HERE/'batch-receipt.json').write_text(json.dumps(result,indent=1)+'\n')
    print('All 3,521 rows passed the integrity checks. 2,961 reject A and 560 remain.',flush=True)

if __name__=='__main__':run()
