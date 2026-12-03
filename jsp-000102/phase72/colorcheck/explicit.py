"""Compare Burnside with explicit images of the other algorithm's physical fillings."""
from check import *
import fill
def cpp():
    s=fill.src()
    group=(C/'rep.cpp').read_text().split('vector<Move> group(W h){',1)[1].split('int main()',1)[0]
    s=s.replace('struct Run{','using Move=array<uint8_t,192>;\nvector<Move> group(W h){'+group+
                '\nW last=0; vector<Move> candidates;\nstruct Run{')
    s=s.replace('    void line(W x){',"""
    set<string> orbits;
    vector<Move> symmetry;
    void line(W x){
        if(!symmetry.size()){
            if(last!=holes){last=holes;candidates=group(holes);}
            for(auto &p:candidates){
                bool ok=true;
                for(int i=0;i<192;i++)if(c[i]!=c[p[i]]){ok=false;break;}
                if(ok)symmetry.push_back(p);
            }
        }
        string best(192,'9');
        for(auto &p:symmetry)for(int b:{0,1}){
            string key(192,'0');
            for(int i=0;i<192;i++)if(c[i]==1){
                key[p[i]]+= b ^ ref[i] ^ int((x>>rootId[root(i)])&1);
            }
            best=min(best,key);
        }
        orbits.insert(best);""")
    return s.replace('<<t.count;', '<<t.count<<" "<<t.orbits.size();')
def main():
    start=cpu();stat=load(D/'burn.json.gz')['checked'];cases=load(D/'check.json.gz')['checked']['outputs']
    checks={}
    with tempfile.TemporaryDirectory()as tmp:
        exe=Path(tmp)/'ex'
        subprocess.run(['g++','-O3','-march=native','-std=c++20','-x','c++','-','-o',exe],input=cpp().encode(),check=True)
        for k,rows in stat['adjustments'].items():
            inp=inputs(k)
            data=''.join(f"{i} {h} "+''.join(str(word>>(2*j)&3)for j in range(192))+'\n'for i,_ in rows for h,word in [inp[i]])
            r=subprocess.check_output([exe],input=data.encode())
            out=[list(map(int,x.split()))for x in r.splitlines()]
            assert len(out)==len(rows)
            for (i,num),v in zip(rows,out):
                assert v[0]==i and v[3]==cases[k]['values'][i] and v[4]==num
            checks[k]=dict(rows=len(rows),physical=sum(q[3]for q in out),orbits=sum(q[4]for q in out))
    files=[D/'explicit.py',D/'burn.json.gz']+[C/k for k in ['count.cpp','fill.py','fill.hpp','rep.cpp']]
    ck=dict(tables=checks,hashes={str(p.relative_to(D.parent)):sha(p.read_bytes()) for p in files})
    dst=D/'explicit.json'
    if '--record'in sys.argv:dst.write_text(json.dumps(dict(checked=ck,cpu_s=cpu()-start),indent=2)+'\n')
    else:assert ck==json.loads(dst.read_text())['checked']
    print(checks,cpu()-start)
if __name__=='__main__':main()
