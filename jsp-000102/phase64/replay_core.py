"""Check the pinned inputs and all primary census outputs from a fresh source directory."""
import argparse,hashlib,json,os,shutil,subprocess,sys,tempfile,time,platform
from pathlib import Path
D=Path(__file__).resolve().parent
P=D.parents[1]
def main():
    p=argparse.ArgumentParser();p.add_argument('--lean',type=Path);p.add_argument('--receipt',type=Path);p.add_argument('--native',action='store_true');o=p.parse_args()
    lock=json.loads((D/'core-lock.json').read_bytes());env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1')
    log={}
    with tempfile.TemporaryDirectory(prefix='q8-dense64-') as tmp:
        root=Path(tmp);work=root/'jsp-000102/phase64'
        for f,h in lock.items():
            data=(P/f).read_bytes();assert hashlib.sha256(data).hexdigest()==h,f
            dest=root/f;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data)
        def run(key,args,wd,environment=env):
            t=time.monotonic();r=subprocess.run(list(map(str,args)),cwd=wd,env=environment,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            output=r.stdout.decode(errors='replace')
            if r.returncode or 'sorryAx' in output:raise RuntimeError(key+'\n'+output[-2400:])
            log[key]=dict(wall_seconds=round(time.monotonic()-t,3),output=output.strip())
            print(key,log[key]['wall_seconds'],flush=True)
        if o.lean:
            lean=o.lean.resolve();version=subprocess.check_output([lean,'--version'],text=True)
            assert '4.19.0' in version;log['lean']=version.strip();le=dict(env,LEAN_PATH=str(work))
            for name in ('WitnessData','Certificate','DirectionProfile','CubeGeometry','Thinning'):
                path=work/f'{name}.lean';shutil.copyfile(root/'jsp-000102/phase56/formal'/path.name,path)
                run(name,[lean,'-j','1','-o',work/f'{name}.olean',path],work,le)
            run('Dense64',[lean,'-j','1',work/'census/Dense64.lean'],work,le)
        if o.native:
            for name in ('run.py --target 132','run.py --target 131','atlas.py','facet.py','transfer.py','verify_duals.py',
                         'period302.py','joint302.py','conditions.py','filter302.py','opts302.py','slot_tables.py','consistency.py','sharpen.py'):
                run(name,[sys.executable,'-B',*name.split()],work/'census')
            for name in ('gluing.py','orbits.py','facet.py','group302.py','conditional.py','period_front.py','layout302.py','propagate302.py','stabilize302.py'):
                run('independent_'+name,[sys.executable,'-B',name],work/'censuscheck')
    if o.receipt:o.receipt.write_text(json.dumps(log,indent=1)+'\n')
if __name__=='__main__':main()
