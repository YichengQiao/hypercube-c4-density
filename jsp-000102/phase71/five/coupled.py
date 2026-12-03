from project import *
from data import inputs
def main():
    start=cpu()
    with tempfile.TemporaryDirectory() as t:
        p=Path(t);prepare(p)
        raw=subprocess.run([p/'scan'],input=(p/'38.in').read_bytes(),capture_output=True,check=True).stdout
        saved=json.loads(gzip.decompress((D/'projection.json.gz').read_bytes()))['checked']['38']
        assert digest(raw)==saved['stage_hash'];raw=raw.splitlines()
        payload=(p/'quota.in').read_bytes()+str(len(raw)).encode()+b'\n'+b'\n'.join(x.split(b' ',1)[1]for x in raw)
        second=subprocess.run([p/'quota'],input=payload,capture_output=True,check=True).stdout
        assert digest(second)==saved['passed_hash']
        (p/'38.keep').write_bytes(b'\n'.join(raw[int(i)]for i in second.splitlines()))
        (p/'common.h').write_text((J/'phase70/deg/extend.cpp').read_text().split('void pairup()')[0])
        subprocess.run(['g++','-O3','-std=c++17','-march=native','-I'+t,D/'width.cpp','-o',p/'exe'],check=True)
        s=subprocess.run([p/'exe','38',p/'38.keep','1','300'],input=inputs(),text=True,capture_output=True,check=True)
    lines=s.stdout.splitlines();tallies=list(map(int,lines[-1].split()))
    assert tallies[0]==132 and all(x.startswith('board ')for x in lines[:-1])
    rows=[list(map(int,l.split()[1:]))for l in lines[:-1]]
    assert len(rows)==tallies[-2]
    result=dict(checked=dict(rows=rows,tallies=tallies,heavy=list(map(int,s.stderr.split()))),cpu_s=cpu()-start)
    out=D/'coupled.json.gz'
    if '--record'in sys.argv:out.write_bytes(gzip.compress(json.dumps(result,separators=(',',':')).encode(),mtime=0))
    else:assert result['checked']==json.loads(gzip.decompress(out.read_bytes()))['checked']
    print(tallies,cpu()-start)
if __name__=='__main__':main()
