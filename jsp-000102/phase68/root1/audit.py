"""Independently enumerate the exact cell-level families from their sixteen join bits."""
import argparse,gzip,hashlib,json,subprocess,tempfile
from pathlib import Path
from run import HERE, J, cost,meter,physical_rows,source
from common import ts,caps
def main(record):
    start=cost()
    queries=sorted({(w,m,caps[w][m]) for _,h,_,g in physical_rows() if g==1
                    for _,slack,areas in ts(1,h,1) for w,m,p,mp in areas if slack==1})
    with tempfile.TemporaryDirectory() as tmp:
        td=Path(tmp);cc=td/'compare.cpp';exe=td/'compare'
        old='int main(int argc,char**argv)';s=source();assert s.count(old)==1
        cc.write_text(s.replace(old,'int unused(int argc,char**argv)')+'\n'+(HERE/'catalog.inc').read_text())
        subprocess.run(['g++','-std=c++20','-O3','-march=native','-Wno-return-type','-include','cinttypes',cc,'-o',exe],check=True)
        raw=subprocess.check_output([exe],input=''.join(f'{w} {m} {c}\n' for w,m,c in queries).encode())
    output=[list(map(int,line.split())) for line in raw.splitlines()]
    assert [tuple(v[:3]) for v in output]==queries
    info=dict(cells=len(queries),opt=sum(x[3] for x in output),one_below=sum(x[4] for x in output),rows=output)
    path=HERE/'audit.json'
    if record:path.write_text(json.dumps(dict(checked=info,cost=meter(start)),separators=(',',':'))+'\n')
    else:assert json.loads(path.read_bytes())['checked']==info
    print('independent physical level comparison',len(queries),info['opt'],info['one_below'],meter(start))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');main(p.parse_args().record)
