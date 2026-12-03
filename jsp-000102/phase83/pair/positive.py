from alone import *
def prepare(t):
    s=(D/'../arms/geo.py').read_text().split('def build(t):')[1].split("    (t/'g.cpp')")[0]
    env={'J':D.parents[1]}
    exec('if True:'+s,env)
    data=replace(env['s'],'       if(h<3','''       if(delta==0)for(int i=0;i<=h;i++){
           if(bad[sub[i]]&~mask[i])return false;
       }
       if(h<3''')
    code=(D/'join.cpp').read_text()
    code=replace(code,'if(quick){','{')
    code=replace(code,'}else inspect(w);','''   if(!z){
                int c=0;for(int q:w)c^=1<<(q%8);
                ++num[pc(c)];
                inspect(w);
           }
        }''')
    code=replace(code,'int main(int argc,char**argv){','int main(int argc,char**argv){')
    code=replace(code,'cerr<<total','cerr<<num[1]<<" "<<num[3]<<" "<<num[5]<<" "<<total')
    cc(t,'pos',data+'long num[8]={};\n'+code)
def run(t):
    prepare(t)
    stats={};out=[set(),set()]
    for a,m,b in rows():
        s=cpu();raw=(t/f'b{a}').read_bytes()
        p=sp.run([t/'pos',str(m),str(50-b)],input=raw,check=True,capture_output=True)
        counts=list(map(int,p.stderr.split()))
        assert p.stdout.count(b'\n')==counts[-1]
        assert counts[3:9]==json.loads((D/'pilot.json').read_bytes())['counts']['w'+str(a)][1:7]
        tally=[0,0]
        for row in p.stdout.splitlines():
            mask=0
            for e in map(int,row.split()):mask^=1<<(e%8)
            i=mask.bit_count()!=1;out[i].add(row);tally[i]+=1
        stats[str(a)]=[counts,tally,g.sha(p.stdout)]
        (t/f'p{a}').write_bytes(p.stdout)
        print(a,counts,tally,cpu()-s,flush=True)
    for i in range(2):
        raw=b'\n'.join(sorted(out[i]))+b'\n'
        (t/f'all{i}').write_bytes(raw)
        stats[f'all{i}']=[len(out[i]),g.sha(raw)]
    return stats
if __name__=='__main__':
    if not __debug__:raise ValueError
    st=cpu();t=Path(sys.argv[1]).resolve()
    receipt(D/'positive.json',dict(checked=run(t),cpu=cpu()-st))
