"""Regenerate and check all 120 full marked CNF refutations in Lean 4.19.0."""
from solve247 import D,J,domains,physical,cpu
import argparse,gzip,hashlib,json,shutil,sys,subprocess,time,tempfile
from pathlib import Path

sys.path.insert(0,str(J/'phase61/shore'))
from compact import compact
BRIDGE=J/'phase68/h11sat'
def sha(src): return hashlib.sha256(src).hexdigest()
def path(style,p):return subprocess.check_output(['wslpath',style,str(p)],text=True).strip()

def render(w,d):
    shutil.copyfile(BRIDGE/'Check68.lean',w/'Check68.lean')
    c=J.parent/'proof/q6_recheck/drat-trim.c'
    subprocess.run(['gcc','-O2',c,'-o',d/'check'],capture_output=True,check=True)
    records=json.loads(gzip.decompress((D/'proofs247.json.gz').read_bytes()))['checked']['certificates']
    reg=domains()[-1]
    assert len(reg)==len(records)==120
    inputs=hashlib.sha256();sizes={};terms=[];batches=[]
    for i,((h,ds,cost),r) in enumerate(zip(reg,records,strict=True)):
        assert (i,hex(h),list(ds),list(cost),False)==(r['id'],r['holes'],r['directions'],r['groups'],r['sat'])
        n,cs,_=physical(h,ds,cost)
        dat=(f'p cnf {n} {len(cs)}\n'+''.join(' '.join(map(str,row))+' 0\n'for row in cs)).encode()
        assert sha(dat)==r['cnf_sha256']
        (d/'f').write_bytes(dat); (d/'p').write_bytes(r['evidence'].encode())
        result=subprocess.run([d/'check','f','p','-L','trace'],cwd=d,capture_output=True,check=True)
        assert b's VERIFIED' in result.stdout
        files=compact(dat,(d/'trace').read_bytes())
        assert [list(map(int,line.split())) for line in files['full.txt'].splitlines()]==cs
        for key,data in sorted(files.items()):
            fn=f'{i}-{key}'
            (w/fn).write_bytes(data);inputs.update(f'{fn} {sha(data)}\n'.encode())
            sizes[key]=sizes.get(key,0)+len(data)
        payload=' '.join(f'(include_str "{i}-{key}")'for key in ['full.txt','core.txt','core.ids','dense.lrat'])
        terms.append(f'packet {i} {h} {list(ds+cost)} {payload}')
        if len(terms)==12:
            name='Three247Batch'+str(len(batches));batches.append(name)
            mod='import Check68\nnamespace Holes68.'+name+'\ndef entries : List Board := [\n'+',\n'.join(terms)+']\n'
            mod+='theorem valid : entries.all checked = true := by native_decide\n'
            mod+='theorem size : entries.length = 12 := rfl\nend Holes68.'+name+'\n'
            (w/(name+'.lean')).write_bytes(mod.encode());terms=[]
    assert not terms
    mod=''.join(f'import {b}\n'for b in batches)+'namespace Holes68.Three247\n'
    mod+='def boards : List Board := '+' ++ '.join(b+'.entries'for b in batches)+'\n'
    mod+='theorem count : boards.length = 120 := by simp [boards, '+', '.join(b+'.size'for b in batches)+']\n'
    mod+='theorem valid : boards.all checked = true := by simp [boards, '+', '.join(b+'.valid'for b in batches)+']\n'
    mod+='''theorem noAssignment (p : Board) (hp : p ∈ boards) (v : Nat → Bool) : ¬ Sat v p.full :=
  fullUnsat p (List.all_eq_true.mp valid p hp) v
#print axioms count
#print axioms noAssignment
end Holes68.Three247
'''
    (w/'Three247.lean').write_bytes(mod.encode())
    mods=['Check68']+batches+['Three247']
    (w/'modules.txt').write_text('\n'.join(mods)+'\n')
    return mods,dict(inputs_sha256=inputs.hexdigest(),sizes=sizes,sources={m:sha((w/(m+'.lean')).read_bytes())for m in mods})
def main():
    p=argparse.ArgumentParser();p.add_argument('--lean',required=True,type=Path);p.add_argument('--record',action='store_true')
    p.add_argument('--export',type=Path,help='keep the generated project and compiled modules in this new directory')
    args=p.parse_args();lean=args.lean.resolve(); win=lean.suffix=='.exe'
    a,b=cpu(),time.monotonic()
    ver=subprocess.check_output([lean,'--version'],text=True).strip()
    assert 'version 4.19.0' in ver and '6caaee842e94' in ver
    place=path('-u',subprocess.check_output(['python.exe','-c','import tempfile;print(tempfile.gettempdir())'],text=True).strip())if win else None
    with tempfile.TemporaryDirectory(dir=place) as home,tempfile.TemporaryDirectory() as scratch:
        w=Path(home);d=Path(scratch)
        if args.export:
            w=args.export.resolve();w.mkdir(parents=True,exist_ok=False)
        mods,checks=render(w,d)
        meter=(BRIDGE/'compile.py').read_text()
        meter=meter.replace("        stats[name]=", "        assert rss<1450000\n        stats[name]=")
        (w/'meter.py').write_bytes(meter.encode())
        cmd=(['python.exe',path('-w',w/'meter.py'),path('-w',lean),path('-w',w)] if win else [sys.executable,w/'meter.py',lean,w])+mods
        logs=json.loads(subprocess.check_output(cmd,text=True))
        checks['axioms']=logs['Three247']['output']
        maxrss=max(x['peak_KiB'] for x in logs.values());assert maxrss<1450000
    info=dict(checked=checks,lean_version=ver,modules=logs,
        cpu_s=round(cpu()-a+(sum(x['cpu_s']for x in logs.values())if win else 0),3),
        wall_s=round(time.monotonic()-b,3),peak_lean_kib=maxrss)
    rec=D/'lrat247.json'
    if args.record:rec.write_text(json.dumps(info,indent=2)+'\n')
    else:assert json.loads(rec.read_bytes())['checked']==checks
    print('120 full CNFs; CPU, wall, peak',info['cpu_s'],info['wall_s'],maxrss,checks['axioms'])
if __name__=='__main__':main()

