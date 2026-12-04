"""Clean pure-kernel check of the 64 complete materialized CNFs."""
from run import *
def cpu(p):
    if os.name=='nt':
        import ctypes
        from ctypes import wintypes
        t=[ctypes.c_uint64() for _ in range(4)]
        assert ctypes.windll.kernel32.GetProcessTimes(
            wintypes.HANDLE(int(p._handle)),*(ctypes.byref(a)for a in t))
        return (t[2].value+t[3].value)*1e-7
    return os.times().children_user+os.times().children_system
def main():
    if not __debug__:raise ValueError
    a=argparse.ArgumentParser()
    a.add_argument('--lean',required=True)
    a.add_argument('--record',action='store_true')
    a.add_argument('--sources',type=Path)
    a.add_argument('--export',type=Path)
    args=a.parse_args()
    receipt=P/'full.json'
    refs=['MixKernel92.lean','Dense92.lean','dense.py','full.py','extract.py','prove.py','archive.py','run.py','../'+'../phase91/mix3/index.json']
    out=dict(files={n:H((P/n).read_bytes().replace(b'\r\n',b'\n')) for n in refs},
             archive=H((P/'packets.json.gz').read_bytes()),modules=[])
    got=None if args.record else json.loads(receipt.read_text())
    if got:assert got['files']==out['files']and got['archive']==out['archive']
    with tempfile.TemporaryDirectory()as temp:
        d=(args.export or Path(temp)).resolve();d.mkdir(exist_ok=True)
        assert not any(d.iterdir())
        env=os.environ.copy();env['LEAN_PATH']=str(d)
        def run(name,s):
            start=time.monotonic()
            sha=H(s)
            file=d/(name+'.lean');file.write_bytes(s)
            if got:assert got['modules'][len(out['modules'])]['sha256']==sha
            earlier=0 if os.name=='nt'else cpu(None)
            with subprocess.Popen([args.lean,'-s','65536','-o',name+'.olean',file.name],
                 cwd=d,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)as p:
                m=p.communicate(timeout=180)[0].decode()
                seconds=cpu(p)-earlier
                if p.returncode:print(m[:700]);raise RuntimeError(p.returncode)
            lines=m.splitlines()
            if name.startswith('Full'):
                k='MixKernel92.C'+name[4:]
                assert lines==[f"'{k}.included' does not depend on any axioms",
                               f"'{k}.noModel' depends on axioms: [propext, Quot.sound]"],lines
            else:assert all(x not in m for x in ['sorry','native','ofReduceBool'])
            out['modules'].append(dict(module=name,sha256=sha,axioms=lines,cpu=seconds,wall=time.monotonic()-start))
            print(name,round(seconds,3),flush=True)
        for n in ['MixKernel92','Dense92']:run(n,(P/(n+'.lean')).read_bytes().replace(b'\r\n',b'\n'))
        src=args.sources
        if not src:
            import dense
            src=d/'input';src.mkdir()
            dense.export(src,range(64))
        for i in range(64):
            name='Full'+str(i)
            run(name,(src/(name+'.lean')).read_bytes())
            if not args.export:
                (d/(name+'.lean')).unlink();(d/(name+'.olean')).unlink()
        print('Lean CPU',sum(x['cpu']for x in out['modules']),'wall',sum(x['wall']for x in out['modules']))
        if args.record:
            assert not receipt.exists()
            receipt.write_text(json.dumps(out,indent=1)+'\n')
        else:
            for item in (out,got):
                for row in item['modules']:
                    del row['cpu'];del row['wall']
            assert got==out
if __name__=='__main__':main()
