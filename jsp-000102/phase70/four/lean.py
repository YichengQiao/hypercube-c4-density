import argparse,shutil,re
from prove import *
sys.path.insert(0,str(J/'phase61/shore'))
from compact import compact
def prepare_files(wd):
    check=J/'phase68/h11sat/Check68.lean'
    if (wd/'Check68.lean').exists():assert (wd/'Check68.lean').read_bytes()==check.read_bytes()
    else:shutil.copyfile(check,wd/check.name)
    modules=['Check68'];entries=[];ids=[];files={}
    with tempfile.TemporaryDirectory()as t:
        for id,row,raw,lr in prepare(Path(t),lr=True):
            pf='four'+str(id)+'-';ids.append(id)
            for key,value in compact(raw,lr).items():
                (wd/(pf+key)).write_bytes(value);files[pf+key]=sha(value)
            code='packet '+str(id)+' '+str(row[0]+(row[1]<<32))+' '+str(list(columns(row))+row[12:])
            for key in ['full.txt','core.txt','core.ids','dense.lrat']:code+=' (include_str "'+pf+key+'")'
            entries.append(code)
    for i in range(0,len(entries),5):
        name='FourBatch%02d'%(i//5);modules.append(name)
        s=f'import Check68\nnamespace Four70.{name}\nopen Holes68\ndef cases : List Board := [\n'+',\n'.join(entries[i:i+5])+']\ntheorem validated : cases.all checked = true := by native_decide\nend Four70.'+name+'\n'
        (wd/(name+'.lean')).write_text(s)
    names=modules[1:];s=''.join('import '+q+'\n' for q in names)+'namespace Four70\nopen Holes68\n'
    s+='def cases : List Board := '+' ++ '.join(q+'.cases'for q in names)+'\n'
    s+='theorem ids : cases.map Board.id = '+str(ids)+' := by native_decide\n'
    s+='theorem checkedAll : cases.all checked = true := by simp [cases,List.all_append,'+','.join(q+'.validated'for q in names)+']\n'
    s+='theorem allFullUnsat (p : Board) (hp : p ∈ cases) (v : Nat → Bool) : ¬ Sat v p.full := fullUnsat p (List.all_eq_true.mp checkedAll p hp) v\n#print axioms allFullUnsat\nend Four70\n'
    (wd/'Four70.lean').write_text(s);modules.append('Four70')
    for name in modules:files[name+'.lean']=sha((wd/(name+'.lean')).read_bytes())
    return modules,files
def run(args):
    start=cpu();wall=time.monotonic();out=D/'lean.json'
    if args.emit:
        target=Path(args.emit);target.mkdir(parents=True,exist_ok=True)
        modules,files=prepare_files(target)
        assert json.loads(out.read_bytes())['checked']['files']==files
        print(*modules);return
    lean=Path(args.lean).resolve();win=str(lean).endswith('.exe')
    ver=subprocess.check_output([lean,'--version'],text=True).strip()
    assert '4.19.0,' in ver and '6caaee842e94' in ver
    host=None;driver=J/'phase68/h11sat/compile.py'
    convert=lambda p:subprocess.check_output(['wslpath','-w',str(p)],text=True).strip()
    if win:
        tmp=subprocess.check_output(['python.exe','-c','import tempfile; print(tempfile.gettempdir())'],text=True).strip()
        host=subprocess.check_output(['wslpath','-u',tmp],text=True).strip()
    with tempfile.TemporaryDirectory(dir=host)as wd:
        modules,files=prepare_files(Path(wd))
        cmd=['python.exe',convert(driver),convert(lean),convert(wd)] if win else [sys.executable,'-B',str(driver),str(lean),wd]
        stats=json.loads(subprocess.check_output(cmd+modules,text=True))
    cost=round(cpu()-start+(sum(r['cpu_s']for r in stats.values())if win else 0),3)
    ck=dict(files=files,output=stats['Four70']['output'])
    if args.record:out.write_bytes(packed(dict(checked=ck,metrics=stats,cpu_s=cost,wall_s=round(time.monotonic()-wall,3),platform=ver))+b'\n')
    else:assert ck==json.loads(out.read_bytes())['checked']
    print(len(files),cost,ck['output'])
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--lean');p.add_argument('--emit');p.add_argument('--record',action='store_true')
    run(p.parse_args())

