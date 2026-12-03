"""Rebuild the actual Q6 atlas and compile the prescribed-vertex extremal result with an empty Lean path."""
from pathlib import Path
from hashlib import sha256
import argparse, gzip, json, os, shutil, subprocess, tempfile, time
D=Path(__file__).resolve().parent
def main():
    arg=argparse.ArgumentParser();arg.add_argument('--lean',required=True,type=Path);arg.add_argument('--record',action='store_true');args=arg.parse_args()
    exe=str(args.lean.resolve());ver=subprocess.check_output([exe,'--version'],text=True).strip();assert '4.19.0' in ver
    old=json.loads((D/'kernel.json').read_bytes())['checked']
    with tempfile.TemporaryDirectory() as td:
        t=Path(td)
        dat=b''.join((''.join(' '.join(map(str,row[:6]))+'\n' for row in json.loads(gzip.decompress(
            (D.parents[1]/f'phase64/census/atlas{n}.json.gz').read_bytes()))['graphs'])).encode() for n in (131,132))
        assert sha256(dat).hexdigest()==old['atlas']
        (t/'q6.txt').write_bytes(dat);info=[];elapsed=[];hashes={}
        for name in ('Centered67','ExactCenter67'):
            src=t/(name+'.lean');shutil.copyfile(D/src.name,src);hashes[name]=sha256(src.read_bytes()).hexdigest()
            if name=='Centered67':assert hashes[name]==old['source']
            start=time.perf_counter()
            proc=subprocess.run([exe,'-j','1','-o',str(t/(name+'.olean')),str(src)],cwd=t,env={**os.environ,'LEAN_PATH':str(t)},
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding='utf-8')
            elapsed.append(round(time.perf_counter()-start,3))
            assert proc.returncode==0,proc.stdout
            out=[s for s in proc.stdout.splitlines() if 'depends on axioms:' in s];assert all('sorryAx' not in s for s in out)
            if name=='Centered67':assert out==old['axioms']
            else:assert len(out)==3
            info+=out
        record=dict(atlas=old['atlas'],sources=hashes,axioms=info)
        receipt=D/'exact-kernel.json'
        if args.record:receipt.write_text(json.dumps(dict(checked=record,version=ver,wall_seconds_by_module=elapsed),indent=1)+'\n')
        else:assert record==json.loads(receipt.read_bytes())['checked']
        print(info[-3:],elapsed)
if __name__=='__main__':main()

