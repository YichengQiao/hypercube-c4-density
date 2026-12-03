"""Fresh-directory replay of the arithmetic and all concrete terminal theorems."""
import argparse, hashlib, json, os, shutil, subprocess, sys, tempfile, time
from pathlib import Path
D=Path(__file__).resolve().parent
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--lean',default='lean');ap.add_argument('--record',action='store_true')
    args=ap.parse_args()
    exe=Path(shutil.which(args.lean) or args.lean).resolve()
    version=subprocess.check_output([exe,'--version'],text=True).strip()
    assert '4.19.0' in version and '6caaee842e94' in version
    subprocess.run([sys.executable,'-B',D/'generate.py'],check=True)
    clock={};checked={}
    with tempfile.TemporaryDirectory() as tmp:
        p=Path(tmp)
        for name in ['Thin69','ThinData69']:
            file=name+'.lean';raw=(D/file).read_bytes();(p/file).write_bytes(raw)
            t=time.monotonic()
            text=subprocess.check_output([exe,'-j1','-o',name+'.olean',file],
                env=dict(os.environ,LEAN_PATH=tmp),cwd=tmp,text=True,encoding='utf-8')
            clock[name]=round(time.monotonic()-t,3)
            checked[name]=dict(sha256=hashlib.sha256(raw).hexdigest(),axioms=text.strip().splitlines())
            print(name,text.strip(),clock[name],flush=True)
        assert "'ThinData69.all_ready' does not depend on any axioms" in checked['ThinData69']['axioms']
        assert "'ThinData69.all_terminals' depends on axioms: [propext, Quot.sound]" in checked['ThinData69']['axioms']
    out=D/'cold.json'
    if args.record:out.write_text(json.dumps(dict(checked=checked,version=version,wall_seconds=clock),indent=1)+'\n')
    else:assert checked==json.loads(out.read_bytes())['checked']
if __name__=='__main__': main()

