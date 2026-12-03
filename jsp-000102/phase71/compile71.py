"""Compile each isolated input group once, then check the combined theorem."""
import argparse, hashlib, json, os, shutil, subprocess, sys, tarfile
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase69'))
from clean import build

ROOTS={'base':'Paper70','group':'Grouped71_0_1055','adj':'Adj70',
       'four':'FourCase71','five':'FiveCase71','j42':'EndCase71','final':'Paper71'}

def digest(buf):
    return hashlib.sha256(buf).hexdigest()

def put(f,buf):
    if f.exists():
        assert f.read_bytes()==buf,f.name
    else:
        with f.open('xb')as out:
            out.write(buf)

def unpack(w,source):
    hs=hashlib.sha256()
    with tarfile.open(source,'r|*')as tar:
        for item in tar:
            name=item.name
            if not item.isfile() or Path(name).name!=name or name.endswith('.olean'):
                raise ValueError(name)
            buf=tar.extractfile(item).read()
            hs.update(f'{digest(buf)} {name}\n'.encode())
            put(w/name,buf)
    return hs.hexdigest()

def compile_modules(exe,w,group):
    exe=str(Path(shutil.which(exe)).resolve())
    version=subprocess.check_output([exe,'--version'],text=True).strip()
    assert 'version 4.19.0,' in version and '6caaee842e94' in version
    done={}
    for file in w.glob('build71-*.log'):
        for line in file.read_text(encoding='utf8').splitlines():
            name,row=json.loads(line)
            done[name]=row
    def compile_one(name):
        if name.split('.')[0] in ('Lean','Std','Init'):
            return
        src=(w/(name+'.lean')).read_bytes()
        if name in done:
            assert done[name]['sha']==digest(src) and (w/(name+'.olean')).is_file()
            return
        for line in src.decode().splitlines():
            if line.startswith('import '):
                compile_one(line.split()[1])
        result=build(exe,w,name)
        row=dict(sha=digest(src),**result)
        with (w/f'build71-{group}.log').open('a',encoding='utf8') as log:
            print(json.dumps([name,row]),file=log)
        done[name]=row
        print(name,result['cpu_s'],flush=True)
    compile_one(ROOTS[group])
    return dict(version=version,cpu_s=round(sum(r['cpu_s']for r in done.values()),3),modules=done)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('group',choices=list(ROOTS))
    parser.add_argument('work',type=Path)
    parser.add_argument('--lean',default='lean')
    parser.add_argument('--archive',type=Path)
    parser.add_argument('--receipt',type=Path)
    args=parser.parse_args()
    w=args.work.resolve()
    if args.group=='base':
        w.mkdir()
        args.archive=D.parent/'phase70/lean-source.tar.xz'
    if args.archive:
        fingerprint=unpack(w,args.archive)
        (w/f'{args.group}.digest').write_text(fingerprint+'\n')
    if args.group=='final':
        for path in list(D.glob('*.lean'))+list((D/'sites').glob('*.lean'))+list((D/'sites').glob('*.txt')):
            put(w/path.name,path.read_bytes())
        for name in ['Winner71.lean','q7-299.edges']:
            put(w/name,(D/'column'/name).read_bytes())
    result=compile_modules(args.lean,w,args.group)
    result['inputs']={p.stem:p.read_text().strip()for p in w.glob('*.digest')}
    if args.receipt:
        assert args.group=='final' and set(ROOTS.values())<=result['modules'].keys()
        args.receipt.write_bytes((json.dumps(result,indent=1)+'\n').encode())
    print('modules',len(result['modules']),'cumulative CPU seconds',result['cpu_s'])

if __name__=='__main__':
    main()
