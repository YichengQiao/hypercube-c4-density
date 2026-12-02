"""Full d=2 physical partition screening, counted in translation-normalized quotient coordinates."""
from pathlib import Path
import argparse,json,resource,subprocess,tempfile,time
P=Path(__file__).resolve().parent
def run(record,first):
    rows=json.loads((P/'count.json').read_bytes())['checked']['classes']
    if first:rows=rows[:1]
    st=time.monotonic();cpu=time.process_time()
    with tempfile.TemporaryDirectory() as d:
        exe=Path(d)/'screen'
        subprocess.run(['g++','-std=c++20','-O3','-mpopcnt',str(P/'sections.cpp'),'-o',exe],check=True)
        result=subprocess.check_output([exe],input=''.join(' '.join(map(str,r['physical_axes']))+'\n' for r in rows).encode()).splitlines()
    table=[];labels=0
    for line,r in zip(result,rows,strict=True):
        distinct,rooted,higher,survive=map(int,line.split());assert 0<=survive<=64376832
        labels+=r['spaces']*survive
        table.append(dict(weights=r['weights'],distinct_planes=distinct,passing_with_zero=rooted,
                          passing_higher=higher,passing_exact_per_space=survive))
    facts=dict(rows=table,passing_exact_labelled=labels);u=resource.getrusage(resource.RUSAGE_CHILDREN)
    cost=dict(cpu=round(time.process_time()-cpu+u.ru_utime+u.ru_stime,4),elapsed=round(time.monotonic()-st,4),peak_KiB=u.ru_maxrss)
    dest=P/('one-section.json' if first else 'sections.json')
    if record:dest.write_text(json.dumps(dict(checked=facts,cost=cost),indent=1)+'\n')
    else:assert facts==json.loads(dest.read_bytes())['checked']
    print([(r['weights'],r['passing_exact_per_space']) for r in table],labels,cost)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');p.add_argument('--first',action='store_true');a=p.parse_args();run(a.record,a.first)
