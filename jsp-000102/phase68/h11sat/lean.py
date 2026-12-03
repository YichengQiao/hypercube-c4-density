"""Rebuild 83 complete signed formulas, translate the archived DRATs, and verify them in Lean."""
import argparse,gzip,hashlib,json,re,shutil,subprocess,sys,tempfile,time
from pathlib import Path
from solve import D,J,cpu,dimacs,formula,inputs,sha
sys.path.insert(0,str(J/'phase61/shore'))
from compact import compact
def prepare(wd,work,bridge,total):
    if total==246:
        records=json.loads((D/'raw.json').read_bytes())['checked']['rows'];cases=inputs()
    else:
        cases=json.loads((D.parent/'eleven/245.json').read_bytes())['checked']['rows']
        assert len(cases)==355 and all(r['result'] is False for r in cases)
    shutil.copyfile(D/'Check68.lean',wd/'Check68.lean')
    src=J.parent/'proof/q6_recheck/drat-trim.c'
    subprocess.run(['gcc','-O2',src,'-o',work/'check'],capture_output=True,check=True)
    desc=[];groups=[];meta=[]
    if bridge:
        from semantic import labels
        shutil.copyfile(D/'Bridge68.lean',wd/'Bridge68.lean')
        shutil.copyfile(J/'phase63/localproof/LocalCaps63.lean',wd/'LocalCaps63.lean')
    for j,r in enumerate(cases):
        h=int(r['holes'],0);g=r['degrees'];n,cs=formula(h,g);b=dimacs(n,cs)
        assert h.bit_count()==11 and sum(g)==total
        if total==246:
            ix,h0,g0,n0,m,pf,fh=records[j];assert [ix,h0,g0,n0,m,fh]==[j,h,g,n,len(cs),sha(b)]
            state,fn,ph,sz=pf;z=(D/fn).read_bytes();assert state=='UNSAT' and sha(z)==ph and len(z)==sz
        else:
            assert r['cnf']==sha(b);z=(D.parent/'eleven/245-proofs'/r['proof']).read_bytes()
        (work/'formula').write_bytes(b);(work/'proof').write_bytes(gzip.decompress(z))
        p=subprocess.run([work/'check','formula','proof','-L','trace'],cwd=work,capture_output=True)
        assert p.returncode==0 and b's VERIFIED' in p.stdout
        lr=(work/'trace').read_bytes();files=compact(b,lr)
        names=['full.txt','core.txt','core.ids','dense.lrat']
        extra=''
        if bridge:
            tags,rules=labels(h,g,n,cs)
            files['vars.txt']=tags;files['rules.txt']=rules
            extra=f' (wire (include_str "{j}-vars.txt") (include_str "{j}-rules.txt"))'
        for name,data in files.items():(wd/f'{j}-{name}').write_bytes(data)
        value=f'packet {j} {h} [{",".join(map(str,g))}] '+' '.join(f'(include_str "{j}-{nm}")' for nm in names)
        desc.append('('+value+')' if not bridge else '⟨('+value+'),'+extra.strip()+'⟩')
        meta.append([j,sha(b),sha(lr),len(lr),{nm:sha(v) for nm,v in files.items()}])
        if len(desc)==10 or j==len(cases)-1:
            group=f'Batch{len(groups):02}';groups.append(group)
            if not bridge:
                code='import Check68\nnamespace Holes68.'+group+'\nopen Holes68\ndef entries : List Board := [\n'+',\n'.join(desc)+']\n' + 'theorem validated : entries.all checked = true := by native_decide\nend Holes68.'+group+'\n'
            else:
                code='import Bridge68\nnamespace Holes68.'+group+'\nopen Holes68 Physical\ndef entries : List Wired := [\n'+',\n'.join(desc)+']\n'+'theorem validated : entries.all certified = true := by native_decide\nend Holes68.'+group+'\n'
            (wd/(group+'.lean')).write_text(code);desc=[]
    prefix='import '+'\nimport '.join(groups)+'\nnamespace Holes68\n'
    lst=' ++ '.join(k+'.entries' for k in groups)
    vs='['+','.join(k+'.validated' for k in groups)+']'
    if not bridge:
        tail=f'def cases : List Board := {lst}\ntheorem checkedAll : cases.all checked = true := by simp [cases,List.all_append,'+','.join(k+'.validated' for k in groups)+']\ntheorem cases83 : cases.map Board.id = List.range 83 := by native_decide\ntheorem allFullUnsat (p : Board) (hp : p ∈ cases) (v : Nat → Bool) : ¬ Sat v p.full := fullUnsat p (List.all_eq_true.mp checkedAll p hp) v\n#print axioms allFullUnsat\n'
    else:
        from semantic import final_text
        tail=final_text(lst,groups,len(cases))
    if total==245:
        prefix+='namespace H245\n'
        tail=tail.replace('cases83','cases355').replace('List.range 83','List.range 355')+'end H245\n'
    (wd/'Summary68.lean').write_text(prefix+tail+'end Holes68\n')
    return ['Check68']+(['LocalCaps63','Bridge68'] if bridge else [])+groups+['Summary68'],meta
def run(a):
    t=cpu();start=time.monotonic();lean=str(Path(a.lean).resolve());win=lean.endswith('.exe')
    convert=lambda s:subprocess.check_output(['wslpath','-w',str(s)],text=True).strip()
    ver=subprocess.check_output([lean,'--version'],text=True).strip()
    assert re.fullmatch(r'Lean \(version 4\.19\.0, [\w+.\-]+, commit 6caaee842e94, Release\)',ver)
    where=Path(a.stage).resolve() if a.stage else None
    if win and where is None:
        wtemp=subprocess.check_output(['python.exe','-c','import tempfile; print(tempfile.gettempdir())'],text=True).strip()
        where=Path(subprocess.check_output(['wslpath','-u',wtemp],text=True).strip())
    with tempfile.TemporaryDirectory(dir=where,prefix='h11-witness-') as t0,tempfile.TemporaryDirectory() as t1:
        wd=Path(t0);work=Path(t1)
        modules,meta=prepare(wd,work,a.bridge,a.horizontal)
        if win:
            args=['python.exe',convert(D/'compile.py'),convert(lean),convert(wd),*modules]
        else:args=[sys.executable,'-B',str(D/'compile.py'),lean,str(wd),*modules]
        metrics=json.loads(subprocess.check_output(args,text=True));outs={k:v['output'] for k,v in metrics.items()}
        ck=dict(version='4.19.0@6caaee842e94',rows=meta,output=outs,modules={m:sha((wd/(m+'.lean')).read_bytes()) for m in modules})
    met=dict(platform=ver,wall_s=round(time.monotonic()-start,3),cpu_s=round(cpu()-t+(sum(v['cpu_s'] for v in metrics.values()) if win else 0),3),
             peak_lean_KiB=max(v['peak_KiB'] for v in metrics.values()),modules=metrics)
    dest=D/(('bridge' if a.bridge else 'lean')+('245' if a.horizontal==245 else '')+'.json')
    if a.record:dest.write_text(json.dumps(dict(checked=ck,cost=met),separators=(',',':'))+'\n')
    else:assert json.loads(dest.read_bytes())['checked']==ck
    print(len(meta),'full physical CNFs',met['cpu_s'],met['wall_s'],met['peak_lean_KiB'],outs['Summary68'])
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--lean',required=True);p.add_argument('--stage');p.add_argument('--horizontal',type=int,choices=(245,246),default=246);p.add_argument('--bridge',action='store_true');p.add_argument('--record',action='store_true')
    run(p.parse_args())
