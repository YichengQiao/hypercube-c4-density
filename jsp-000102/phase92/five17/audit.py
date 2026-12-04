from pilot import *
def audit(t,record=False):
    start=cpu()
    q=(J/'phase87/arms/reverse.cpp').read_text()
    (t/'reverse.cpp').write_text(q.replace('15','17').replace('52','54').replace('n==6','n==7'))
    cc(t/'reverse.cpp',t/'reverse')
    q=(J/'phase87/arms/audit.cpp').read_text().replace('15','17')
    q=edit(q,'if(weight<0)return true;',"""if(weight<0)return true;
      if(weight==0){
         int a=0;
         for(int x:s) if(find(s.begin(),s.end(),x^128)==s.end())
             a+=mark[8*(x%128)+7]?-1:1;
         if(a<0)return true;
      }""")
    (t/'key.hpp').write_text((t/'key.cpp').read_text().split('int main()')[0])
    (t/'audit.cpp').write_text(q);cc(t/'audit.cpp',t/'audit')
    trace={}
    with (t/'checks').open('wb')as f:
        for z,n,a,m,b in rows():
            raw=sp.check_output([t/('small'if m==7 else 'upper'),str(m),str(3*m-b//2)],stderr=sp.DEVNULL)
            result=sp.check_output([t/'reverse',str(z),str(m),str(54-b)],input=raw)
            name=f'w{z}_{n}_{a}';r=json.loads((D/f'{z}{n}.json').read_bytes())['checked']
            cnt=next(x[2][2]for x in r if x[0]==name)
            assert result.count(b'\n')==cnt,name
            if cnt:trace[name]=[cnt,sha(result)];f.write(result)
    with (t/'checks').open('rb')as f:
        data=list(map(int,sp.check_output([t/'audit',t/'reps'],stdin=f).split()))
    assert data[0]==data[1] and data[2]+data[3]==sum(i[0]for i in trace.values())
    obj=dict(summary=data,trace=trace)
    print(data,cpu()-start,flush=True);f=D/'audit.json'
    if record:f.write_text(json.dumps(dict(checked=obj,cpu=cpu()-start),indent=1)+'\n')
    else:assert json.loads(f.read_bytes())['checked']==obj
if __name__=='__main__':
    assert __debug__
    audit(Path(sys.argv[1]),'--record'in sys.argv)
