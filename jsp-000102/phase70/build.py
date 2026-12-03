"""Build the combined proof from an empty directory. Use Linux or WSL for staging."""
import argparse
import hashlib
import json
import re
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
import zipfile

D = Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase69'))
import clean


def put(dest,data):
    if dest.exists():
        assert dest.read_bytes()==data,dest
    else:
        dest.write_bytes(data)


def basis(w):
    src=clean.inputs()
    order,deps,includes=clean.order(src)
    need={'Paper69','Balance69','Quarter69'}
    for mod in reversed(order):
        if mod in need:
            need.update(deps[mod])
    for mod in order:
        if mod in need:
            for name in [mod+'.lean',*includes[mod]]:
                put(w/name,src[name][1])
    for name in ('Tables70.lean','positive.txt','charts70.txt','rows70.txt','deg/Opposite70.lean','deg/patterns.txt'):
        put(w/Path(name).name,(D/name).read_bytes())


def stage(output):
    """Convert the pinned traces in a Linux temporary directory."""
    with tempfile.TemporaryDirectory() as temp:
        tmp=Path(temp)
        w=tmp/'combined'
        w.mkdir()
        basis(w)
        for mod in ('Proof70','Charges70','Arms70','Wired70','Slots70','Physical70','Paper70'):
            put(w/(mod+'.lean'),(D/(mod+'.lean')).read_bytes())
        subprocess.run([sys.executable,'-B',D/'annotate.py',w],check=True)
        with zipfile.ZipFile(D.parent/'phase69/terminal87/lean-source.zip') as source:
            for name in source.namelist():
                if name=='modules.txt':
                    continue
                assert Path(name).name==name
                data=source.read(name)
                # Namespace the prior text inputs to preserve both batches.
                if name.endswith('.lean') and name.startswith('Tight69'):
                    data=re.sub(rb'include_str "(?=\d)',b'include_str "tight-',data)
                elif name[0].isdigit():
                    name='tight-'+name
                put(w/name,data)
        for label in ('near','balanced','old','four'):
            sub=tmp/label
            if label=='four':
                args=[D/'four/lean.py','--emit',sub]
            else:
                args=[D/'near/prove.py','--render','--export',sub]
                if label!='near':
                    args+=['--'+label]
            subprocess.run([sys.executable,'-B',*args],check=True)
            for f in sub.iterdir():
                if f.name!='modules.txt':
                    put(w/f.name,f.read_bytes())
        with tarfile.open(output,'x:xz',preset=6,format=tarfile.USTAR_FORMAT) as z:
            for f in sorted(w.iterdir()):
                meta=tarfile.TarInfo(f.name)
                meta.size=f.stat().st_size
                with f.open('rb') as src:
                    z.addfile(meta,src)
        print(len(list(w.iterdir())),'files staged')


def compile_all(w,exe,receipt,roots):
    exe = str(Path(shutil.which(exe)).resolve())
    version = subprocess.check_output([exe,'--version'],text=True).strip()
    assert 'version 4.19.0,' in version and '6caaee842e94' in version,version
    data={}
    def visit(name):
        if name in data:
            return
        source = (w/(name+'.lean')).read_bytes()
        imports = [l.split()[1] for l in source.decode().splitlines() if l.startswith('import ')]
        for dep in imports:
            if dep.split('.')[0] not in ('Lean','Std','Init'):
                visit(dep)
        check = clean.build(exe,w,name)
        data[name]=dict(sha=hashlib.sha256(source).hexdigest(),**check)
        with (w/'compile.log').open('a',encoding='utf8') as log:
            print(json.dumps([name,data[name]]),file=log)
        print(name,check['cpu_s'],flush=True)
    for mod in roots:
        visit(mod)
    cpu=round(sum(r['cpu_s'] for r in data.values()),3)
    print(len(data),cpu,'CPU seconds')
    if receipt:
        receipt.write_text(json.dumps(dict(version=version,modules=data,cpu_s=cpu),indent=1)+'\n')


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('archive',type=Path)
    ap.add_argument('--stage',action='store_true')
    ap.add_argument('--work',type=Path)
    ap.add_argument('--lean',default='lean')
    ap.add_argument('--receipt',type=Path)
    args=ap.parse_args()
    if args.stage:
        stage(args.archive)
        return
    if not args.work:
        ap.error('provide --work NEW_DIRECTORY for a clean build')
    w=args.work.resolve()
    w.mkdir()
    with tarfile.open(args.archive,'r:xz') as z:
        for entry in z:
            name=entry.name
            if not entry.isfile() or Path(name).name!=name or name.endswith('.olean'):
                raise ValueError(name)
            put(w/name,z.extractfile(entry).read())
    put(w/'Sharp70.lean',(D/'Sharp70.lean').read_bytes())
    compile_all(w,args.lean,args.receipt,['Paper70','Sharp70'])


if __name__=='__main__':
    main()
