"""Recheck physical exports and a fresh proof against prebuilt imports."""
import argparse,time,hashlib,gzip,subprocess,sys,os,tempfile,shutil,json
from pathlib import Path
from pack import D,packing
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def records(doc):
    rows=[]
    for k,r in enumerate(doc):
        line='def chart'+str(k)+' : Record :=\n  ⟨'+r['occupied']+',\n  '
        arrays=['['+','.join('('+str(x)+','+str(y)+')'for x,y in q)+']'for q in r['m']]
        rows.append(line+',\n  '.join(arrays)+', ['+','.join(map(str,r['W']))+']⟩\n')
    return '\n'.join(rows)
def run(o):
    doc=json.loads((D/'pack.json').read_text())['checked']
    raw=json.loads((D/'boards.json').read_text())['checked']
    assert doc==[packing(i,raw)for i in range(3)]
    mod=D/'Exceptional72.lean'
    value=mod.read_text(encoding='utf-8').split('-- Begin physical records\n')[1].split('-- End physical records')[0]
    assert value.strip()==records(doc).strip()
    inputs=[mod,D/'replay.py',D/'pack.py',D/'extract.py',D/'pack.json',D/'boards.json',D.parent/'Paper72.lean']
    importhash={x.relative_to(D.parent).as_posix():digest(x)for x in inputs}
    if not o.lean:print(importhash);return
    folders=[p.resolve()for p in o.path]
    assert any((d/'Paper72.olean').is_file()for d in folders)
    exe=o.lean.resolve();version=subprocess.check_output([exe,'--version'],text=True).strip()
    assert '4.19.0,' in version and '6caaee842e94'in version
    sys.path.insert(0,str(D.parents[1]/'phase68/h11sat'))
    from compile import run as compile_one
    with tempfile.TemporaryDirectory()as t:
        td=Path(t);shutil.copyfile(mod,td/mod.name)
        for path in folders:
            for artifact in path.glob('*.olean'):
                if artifact.name=='Exceptional72.olean':continue
                out=td/artifact.name
                if out.exists():continue
                try:os.link(artifact,out)
                except OSError:shutil.copyfile(artifact,out)
        stat=compile_one(exe,td,['Exceptional72'])['Exceptional72']
    print(stat)
    assert 'Lean.ofReduceBool'not in stat['output']
    ck=dict(sources=importhash,output=stat['output'])
    dst=D/'lean.json'
    if o.record:dst.write_text(json.dumps(dict(checked=ck,metrics=stat,platform=version),indent=2)+'\n')
    else:assert json.loads(dst.read_text())['checked']==ck
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--lean',type=Path)
    p.add_argument('--path',type=Path,nargs='+',default=[D.parents[2]/'.publication-work/cold72'])
    p.add_argument('--record',action='store_true');run(p.parse_args())
