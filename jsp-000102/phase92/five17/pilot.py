from pathlib import Path
D=Path(__file__).resolve().parent
J=D.parents[1]
s=(J/'phase87/arms/geo.py').read_text().split('def geometry')[0]
def edit(s,a,b):
    assert a in s,a
    return s.replace(a,b)
for a,b in [
    ("(P/'join.cpp').read_text()", "join"),
    ("(s+join)","(s.replace('15','17')+join)"),
    ("'57'","'59'"),("==57","==59"),("'114'","'118'"),
    ("(3,6),(2,6),(1,7),(1,6)","(3,7),(2,7),(1,8),(1,7)"),
    ("15-n-z","17-n-z"),("0,53,2","0,55,2"),("52-","54-"),
    ("m==6","m==7"),("26 if n==m else 22","26 if n==m else (24 if m==8 else 22)"),
    ("s[s.index('       if(h<3'):]","tie+s[s.index('       if(h<3'):]")]:s=edit(s,a,b)
tie="""
       if(delta==0){
           int dz=0;
           for(int i=0;i<=h;i++)if(!(mask[i]&128))dz+=st[sub[i]]&128?-1:1;
           if(dz<0)return false;
       }
"""
join=(J/'phase87/arms/join.cpp').read_text()
for a,b in [('15','17'),('114','118'),('!=52','!=54'),('n>=8','n>=9'),
    ('n-5-3*z','n-6-3*z'),('5+3*z-internal-m','6+3*z-internal-m'),('n==6','n==7')]:join=edit(join,a,b)
exec(s)
def test(t,tag,record):
    t.mkdir(exist_ok=True,parents=True);st=cpu()
    if not (t/'join').is_file():build(t)
    out=[]
    for row in rows():
        if str(row[0])+str(row[1])!=tag:continue
        k,q,f=group(t,row);out.append([k,q,f])
    rep=dict(checked=out,cpu=cpu()-st);f=P/(tag+'.json')
    if record:f.write_text(json.dumps(rep,indent=1)+'\n')
    else:assert json.loads(f.read_bytes())['checked']==out
    print('charts',sum(q[1][0]for q in out),'cpu',rep['cpu'],flush=True)
if __name__=='__main__':
    assert __debug__
    for tag in sys.argv[2].split(','):
        test(Path(sys.argv[1]),tag,'--record'in sys.argv)
