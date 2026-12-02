"""Materialize 99 physical factor tables and the small-scope upper certificates."""
from pathlib import Path
import argparse,json
from factors import factors,optimize
HERE=Path(__file__).resolve().parent
def ls(seq):return '['+','.join(map(str,seq))+']'
def label(i):return f'f{i:03}'
def make(record=False):
    data=factors(json.loads((HERE/'small.json').read_bytes())['settings'])
    steps,final=optimize(data,capture=True)
    refs={i:s for i,(s,*_) in enumerate(data)}
    def head(mods):return ''.join('import '+x+'\n' for x in mods)+'\nnamespace Spin401\nopen SpinFactors\nset_option maxRecDepth 60000\nset_option maxHeartbeats 5000000\n\n'
    def decl(i,s,t):return f'def {label(i)} : Factor := ⟨{ls(s)},#{ls(t)}⟩\n'
    files={}
    src=head(['SpinFactors'])
    for i,(s,t,kind,obj) in enumerate(data):
        src+=f'-- {kind} {obj}\n'+decl(i,s,t)
    src+='\ndef input : List Factor := '+ls(map(label,range(len(data))))+'\n'
    files['SpinInput.lean']=src+'end Spin401\n'
    src=head(['SpinInput','SpinCompact','SpinRanges'])+'open SpinCompact\n'
    def code(t):
        assert all(-128<=v<128 for v in t)
        return hex(sum((v+128)<<(8*j) for j,v in enumerate(t)))
    for i,(s,t,_,_) in enumerate(data):
        src+=f'def c{i} := {code(t)}\n'
        src+=f'theorem same{i} (g : Nat → Bool) : eval {label(i)} g = atWord c{i} (word {label(i)}.scope g) := smallTable _ _ _ (by decide +kernel)\n'
    for bag,terms,scope,t,i in steps:
        refs[i]=scope;src+=f'def c{i} := {code(t)}\n'
        src+=f'def {label(i)} : Factor := expand {ls(scope)} c{i}\n'
        src+=f'theorem same{i} (g : Nat → Bool) : eval {label(i)} g = atWord c{i} (word {label(i)}.scope g) := expanded _ _ _\n'
    files['SpinTables.lean']=src+'end Spin401\n'
    chunks=[]
    bands=[steps[j:j+8] for j in range(0,64,8)]+[[s] for s in steps[64:73]]+[steps[73:]]
    for j,ss in enumerate(bands):
        title=f'SpinStep{j:02}';chunks.append(title);src=head(['SpinTables'])+'open SpinCompact\n'
        for bag,terms,scope,_t,i in ss:
            def proj(k):return f'⟨{ls(bag.index(e) for e in refs[k])},c{k}⟩'
            for k in terms+[i]:src+=f'private def p{i}_{k} : View := {proj(k)}\n'
            vs=[f'p{i}_{k}' for k in terms];ov=f'p{i}_{i}'
            src+=f'def b{i} : List Nat := {ls(bag)}\ndef t{i} : List View := {ls(vs)}\n'
            pred=f'(check t{i} {ov})';length=1<<len(bag);width=min(128,length)
            for x in range(0,length,width):
                src+=f'private theorem z{i}_{x}_{width} : Good {pred} {x} {width} := fromRun _ _ _ (by decide +kernel)\n'
            while width<length:
                for x in range(0,length,2*width):
                    src+=f'private theorem z{i}_{x}_{2*width} : Good {pred} {x} {2*width} := joinRuns _ {x} {width} {width} z{i}_{x}_{width} z{i}_{x+width}_{width}\n'
                width*=2
            src+=f'theorem ok{i} (g : Nat → Bool) : score {ls(map(label,terms))} g ≤ eval {label(i)} g :=\n'
            src+='  by\n'
            for k in terms+[i]:
                src+=f'    have h{k} := convert b{i} {label(k)} p{i}_{k} g (by decide +kernel) (same{k} g)\n'
            src+=f'    apply compactUpper b{i} _ t{i} {label(i)} {ov} g _ h{i} (allRuns _ _ z{i}_0_{length})\n'
            src+='    change '+ls(f'eval {label(k)} g' for k in terms)+' = '+ls(f'get {v} (word b{i} g)' for v in vs)+'\n'
            src+='    rw ['+', '.join('h'+str(k) for k in terms)+']\n\n'
        files[title+'.lean']=src+'end Spin401\n'
    src='import Std\nnamespace Spin401Assembly\nset_option maxRecDepth 60000\nset_option maxHeartbeats 5000000\n'
    src+=(HERE/'assemble-helpers.txt').read_text(encoding='utf8')
    def leaf(i):return f'[{i}]' if i<len(data) else f'leaf{i}'
    def expr(parts):
        ans='[]'
        for name in reversed(parts): ans=f'({name} ++ {ans})'
        return ans
    for _,terms,_,_,i in steps:
        src+=f'private def leaf{i} : List Nat := '+expr([leaf(k) for k in terms])+'\n'
    assert len(final)==1
    root=final[0]
    src+=f'private theorem leafPerm : (List.range {len(data)}).Perm leaf{root} := by decide +kernel\n'
    src+='theorem aggregate (v : Nat → Int)\n'
    for _,terms,_,_,i in steps:
        src+=f'    (h{i} : val v {ls(terms)} ≤ v {i})\n'
    src+=f'    : val v (List.range {len(data)}) ≤ v {root} := by\n'
    for _,terms,_,_,i in steps:
        src+=f'  have p{i} : val v leaf{i} ≤ v {i} := Int.le_trans (b := val v {ls(terms)})\n'
        proof='(emptyLeaf v)'
        for k in reversed(terms):
            l=f'(baseLeaf v {k})' if k<len(data) else f'p{k}'
            proof=f'(merge v {l} {proof})'
        src+=f'    {proof} h{i}\n'
    src+=f'  rw [valPerm v leafPerm]; exact p{root}\n'
    files['SpinAssembly.lean']=src.replace('private def val (v','def val (v')+'\nend Spin401Assembly\n'
    src=head(chunks+['SpinAssembly'])
    src+='attribute [local irreducible] eval '+' '.join(map(label,range(root+1)))+'\n'
    def tree(lo,hi):
        if hi-lo==1:return label(lo)
        mid=(lo+hi)//2
        return f'(if i<{mid} then {tree(lo,mid)} else {tree(mid,hi)})'
    src+='private def pick (i : Nat) : Factor := '+tree(0,root+1)+'\n'
    src+='private def ctx (g : Nat → Bool) (i : Nat) := eval (pick i) g\n'
    src+='private theorem mapped (keys : List Nat) (fs : List Factor) (g : Nat → Bool) (h : keys.map pick=fs) :\n'
    src+='    Spin401Assembly.val (ctx g) keys = score fs g := by\n  rw [←h];simp only [Spin401Assembly.val,score,List.map_map,Function.comp_def];rfl\n'
    src+='private theorem switchLe {a b c : Int} (h : a=b) (q : b≤c) : a≤c := by cases h;exact q\n'
    src+='private theorem finishLe {a b c d : Int} (ha : a=b) (hb : b≤c) (hc : c=d) : a≤d := by cases ha;cases hc;exact hb\n'
    for _,terms,_,_,i in steps:
        src+=f'private theorem direct{i} (g : Nat → Bool) : Spin401Assembly.val (ctx g) {ls(terms)} ≤ ctx g {i} := by\n'
        src+=f'  exact switchLe (mapped {ls(terms)} {ls(map(label,terms))} g (by rfl)) (ok{i} g)\n'
    src+=f'private theorem order (g : Nat → Bool) : Spin401Assembly.val (ctx g) (List.range {len(data)}) = score input g :=\n'
    src+='  mapped _ _ _ (by rfl)\n'
    src+=f'theorem score_nonpositive (g : Nat → Bool) : score input g ≤ 0 := by\n'
    src+='  have hh := Spin401Assembly.aggregate (ctx g)\n'
    for _,_,_,_,i in steps:src+=f'    (direct{i} g)\n'
    src+=f'  have sc : {label(root)}.scope=[] := by unfold {label(root)}; rfl\n'
    src+=f'  have last : ctx g {root}=0 := (same{root} g).trans (by rw [sc];rfl)\n'
    src+='  exact finishLe (order g).symm hh last\n'
    src+='#print axioms score_nonpositive\nend Spin401\n'
    files['SpinCertificate.lean']=src
    for name,txt in files.items():
        f=HERE/name
        if record:f.write_bytes(txt.encode())
        assert f.read_bytes()==txt.encode(),name
    print(len(data),'physical factors;',len(steps),'buckets;',len(files),'modules')
if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--record',action='store_true');make(parser.parse_args().record)
