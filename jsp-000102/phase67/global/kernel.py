"""In a new directory, decode both old atlases and the actual 130-edge witness, then run Lean."""
from pathlib import Path
import tempfile,os,hashlib,subprocess,json,gzip,shutil,sys,time,argparse
D=Path(__file__).resolve().parent;P=D.parents[1]/'phase64/census'
def main():
    a=argparse.ArgumentParser();a.add_argument('--lean',required=True,type=Path);a.add_argument('--record',action='store_true');args=a.parse_args()
    exe=args.lean.resolve();ver=subprocess.check_output([exe,'--version'],text=True).strip()
    assert '4.19.0' in ver
    with tempfile.TemporaryDirectory() as t:
        t=Path(t);data=b''
        for e in (131,132):
            rows=json.loads(gzip.decompress((P/f'atlas{e}.json.gz').read_bytes()))['graphs']
            assert len(rows)=={131:12114,132:122}[e]
            data+=(''.join(' '.join(map(str,row[:6]))+'\n' for row in rows)).encode()
        graph=json.loads((D/'center.json').read_bytes())['checked']['control']['edges'];a=[0]*6
        for x,y in graph:
            i=(y^x).bit_length()-1
            a[i]|=1<<((x&((1<<i)-1))|((x>>(i+1))<<i))
        witness=(' '.join(map(str,a))+'\n').encode()
        assert ('def witness : Graph := ['+','.join(map(str,a))+']') in (D/'Centered67.lean').read_text(encoding='utf-8')
        (t/'q6.txt').write_bytes(data);(t/'witness.txt').write_bytes(witness)
        shutil.copyfile(D/'Centered67.lean',t/'Centered67.lean')
        start=time.perf_counter()
        from subprocess import PIPE,STDOUT
        proc=subprocess.run([exe,'-j','1','-o','Centered67.olean',str(t/'Centered67.lean')],cwd=t,env={**os.environ,'LEAN_PATH':str(t)},stdout=PIPE,stderr=STDOUT,text=True,encoding='utf-8')
        if proc.returncode:raise ValueError(proc.stdout)
        info=[s for s in proc.stdout.splitlines() if 'depends on axioms:' in s or 'does not depend on any axioms' in s];assert len(info)==4 and all('sorryAx' not in s for s in info)
        checked=dict(source=hashlib.sha256((t/'Centered67.lean').read_bytes()).hexdigest(),atlas=hashlib.sha256(data).hexdigest(),witness=hashlib.sha256(witness).hexdigest(),axioms=info,version=ver)
        if args.record:(D/'kernel.json').write_text(json.dumps(dict(checked=checked,wall_seconds=round(time.perf_counter()-start,3)),indent=1)+'\n')
        else:
            before=json.loads((D/'kernel.json').read_bytes())['checked']
            for k in ('source','atlas','witness','axioms'):assert checked[k]==before[k]
        print(info,round(time.perf_counter()-start,3))
if __name__=='__main__':main()

