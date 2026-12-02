"""Read-only reproduction of the row 401 physical, factor, and optional Lean checks."""
import argparse,hashlib,json,os,subprocess,sys,tempfile,time
from pathlib import Path
HERE=Path(__file__).resolve().parent

def run():
    parser=argparse.ArgumentParser();parser.add_argument('--lean',help='absolute path to Lean 4.19')
    parser.add_argument('--drat',action='store_true',help='also rebuild the independent C checker; GCC required')
    parser.add_argument('--receipt',type=Path,help='optional location for new runtime measurements')
    a=parser.parse_args()
    for cmd in [['generate_lean.py'],['controls.py'],['factors.py'],['lrat_check.py']]+([['proof.py']] if a.drat else []):
        subprocess.run([sys.executable,'-B',*cmd],cwd=HERE,check=True)
    if not a.lean:return
    sys.path.insert(0,str(HERE.parents[1]/'phase56/profile'))
    from batch_replay import cost
    order=['SpinFactors','SpinInput','SpinCompact','SpinRanges','SpinTables']+[f'SpinStep{i:02}' for i in range(18)]+['SpinAssembly','SpinCertificate']
    costs={}
    with tempfile.TemporaryDirectory(prefix='q857-spin-') as temp:
        env=os.environ.copy();env['LEAN_PATH']=temp
        for name in order:
            st=time.perf_counter()
            proc=subprocess.Popen([a.lean,'-j1','-DwarningAsError=true','-o',str(Path(temp)/(name+'.olean')),name+'.lean'],
                                  cwd=HERE,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding='utf8')
            out=proc.communicate(timeout=180)[0]
            if proc.returncode or 'sorryAx' in out or 'ofReduceBool' in out:sys.exit(out)
            costs[name]=cost(proc,time.perf_counter()-st)
            print(name,costs[name],out.strip(),flush=True)
    assert 'Spin401.score_nonpositive' in out
    report={'modules':costs,'total_wall_s':sum(s['wall_s'] for s in costs.values()),
            'sha256':{n:hashlib.sha256((HERE/(n+'.lean')).read_bytes()).hexdigest() for n in order},
            'last_kernel_report':out.strip()}
    if 'cpu_s' in costs[order[0]]:
        report['total_cpu_s']=sum(s['cpu_s'] for s in costs.values())
        report['max_process_peak_rss_bytes']=max(s['peak_resident_bytes'] for s in costs.values())
    if a.receipt:a.receipt.write_text(json.dumps(report,indent=1)+'\n')
if __name__=='__main__':run()
