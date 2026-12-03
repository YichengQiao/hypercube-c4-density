"""Positive matching controls only. Incomplete as a search at a relaxed quota."""
import sys,gzip,json,tempfile,subprocess,itertools
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'batch'))
import focus
from run import old,load
def work(d,target,group,nb):
    s=focus.source().decode().replace('43',str(128-target)).replace('-85,','-'+str(target)+',')
    s=s.replace('if(t.allow>>h&1){','{')
    s=s.replace('if(complete(extra[h],links[h]))return true;',"""if(complete(extra[h],links[h])){
        if(count>limit)return true;
        cout<<"found "<<t.j<<" "<<h;
        for(auto c:ch)for(auto w:c->g)cout<<" "<<w;
        cout<<endl; exit(0);}""")
    st=old.cpu()
    old.compile(d,s.encode())
    ids,head,rows,groups=load(group,d)
    vals=[]
    for f in (D.parent/'batch').glob(f'b{group}-*.gz'):
        vals.extend(json.load(gzip.open(f))['checked']['rows'])
    score={j:u for j,u,b,n,y in vals}
    import random
    a=sorted(groups[0],key=lambda j:(-score.get(j,0),j))[:nb]
    if target<80:a=random.Random(13).sample(groups[0],nb)
    print('tested',group,ids,len(a),flush=True)
    raw=' '.join(map(str,[*head,len(a),*itertools.chain.from_iterable(rows[j]for j in a)]))
    proc=subprocess.run([d/'scan','2','1000000'],capture_output=True,text=True,input=raw,check=True,timeout=90)
    lines=proc.stdout.splitlines()
    print(lines[-1][:130],len(lines),old.cpu()-st,flush=True)
    if lines[-1].startswith('found'):
        j,h,*cells=map(int,lines[-1].split()[1:])
        val=dict(target=target,idx=ids[h],quota=j,cells=cells,cpu=old.cpu()-st)
        (D/f'hit-{group}-{target}.json').write_text(json.dumps(val)+'\n')
        return True
if __name__=='__main__':
    with tempfile.TemporaryDirectory()as td:
        for target in map(int,sys.argv[3:]):
            if work(Path(td),target,int(sys.argv[1]),int(sys.argv[2])):break
