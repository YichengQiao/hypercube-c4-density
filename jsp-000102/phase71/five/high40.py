from project import *
from data import inputs
from wide40 import source,header
from bothhigh import source as both
def main():
    start=cpu()
    with tempfile.TemporaryDirectory() as t:
        p=Path(t);prepare(p)
        raw=subprocess.run([p/'scan'],input=(p/'40.in').read_bytes(),capture_output=True,check=True).stdout
        saved=json.loads(gzip.decompress((D/'projection.json.gz').read_bytes()))['checked']['40']
        assert digest(raw)==saved['stage_hash'];raw=raw.splitlines()
        payload=(p/'quota.in').read_bytes()+str(len(raw)).encode()+b'\n'+b'\n'.join(x.split(b' ',1)[1]for x in raw)
        second=subprocess.run([p/'quota'],input=payload,capture_output=True,check=True).stdout
        assert digest(second)==saved['passed_hash']
        (p/'40.keep').write_bytes(b'\n'.join(raw[int(i)]for i in second.splitlines()))
        (p/'common.h').write_text((J/'phase70/deg/extend.cpp').read_text().split('void pairup()')[0])
        (p/'joined.cap').write_text(header())
        raw=inputs().splitlines()
        packet='\n'.join(raw[:445]+[(p/'quota.in').read_text()]+raw[445:])
        def compile(code):
            (p/'prog.cpp').write_text(code)
            subprocess.run(['g++','-O3','-std=c++20','-march=native','-I'+str(D),'-I'+t,p/'prog.cpp','-o',p/'exe'],check=True)
        compile(both())
        old=subprocess.run([p/'exe'],input='\n'.join(raw),text=True,capture_output=True,check=True)
        assert old.stderr.strip()=='40' and 'B' not in old.stdout
        assert all(int(line.split()[2])<2 for line in old.stdout.splitlines())
        compile(source())
        s=subprocess.run([p/'exe','40',p/'40.keep','1','10'],input=packet,text=True,capture_output=True,check=True)
    lines=s.stdout.splitlines();tallies=[list(map(int,l.split()))for l in lines[-2:]]
    assert [x[0]for x in tallies]==[131,132] and all(x.startswith('board ')for x in lines[:-2])
    rows=[list(map(int,l.split()[1:]))for l in lines[:-2]]
    assert len(rows)==sum(t[-2] for t in tallies)
    result=dict(checked=dict(rows=rows,bothhigh=old.stdout,tallies=tallies,heavy=list(map(int,s.stderr.split()))),cpu_s=cpu()-start)
    out=D/'high40.json.gz'
    if '--record'in sys.argv:out.write_bytes(gzip.compress(json.dumps(result,separators=(',',':')).encode(),mtime=0))
    else:assert result['checked']==json.loads(gzip.decompress(out.read_bytes()))['checked']
    print(tallies,cpu()-start)
if __name__=='__main__':main()
