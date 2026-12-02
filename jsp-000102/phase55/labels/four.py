from pathlib import Path
import json, subprocess, argparse, time, resource, tempfile
from fractions import Fraction as F
from itertools import combinations
HERE=Path(__file__).resolve().parent
JSP=HERE.parents[1]
SRC=JSP/'baseline/source/asymptotic_05912_flag_algebra'
CAT=JSP/'baseline/source/research_asymptotic_20261031/baseline/full_masks.bin'

def profiles():
    code=(SRC/'independent_verify_track1.cpp').read_text()
    inc=(HERE/'panels.inc').read_text()
    for key,extra in zip(('for (uint32_t h = 0; h < masks.size(); h++)','if (numerator > maximum)','cout << "{\\"status'),inc.split('// SPLIT'),strict=True):
        assert code.count(key)==1
        code=code.replace(key,extra+'\n    '+key)
    with tempfile.TemporaryDirectory() as w:
        tmp=Path(w); (tmp/'test.cpp').write_text(code)
        subprocess.run(['g++','-O3','-std=c++20','-I',SRC,tmp/'test.cpp','-o',tmp/'verify'],check=True)
        proc=subprocess.run([tmp/'verify',CAT,SRC/'q_int64.bin',SRC/'factors_int64.bin','62',SRC/'cop_terms_general.txt',SRC/'cubic_terms.txt'],capture_output=True,check=True)
    base=json.loads(proc.stdout)
    assert base==json.loads((JSP/'baseline/Q4-replay.json').read_bytes())['scores']['track1_cpp']
    return [list(map(int,l.split())) for l in proc.stderr.splitlines()],int(base['common_denominator'])

def solve(rows,den):
    lines=[(F(e,32), F(num,den)-F(e,32)) for e,b,num,word in rows if b==0]
    crosses={F(0)}
    for (a,b),(c,d) in combinations(lines,2):
        if b!=d and (c-a)/(b-d)>=0: crosses.add((c-a)/(b-d))
    intercept,t=min((max(a+b*x for a,b in lines),x) for x in crosses)
    slope=max((F(e,32)+t*(F(v,den)-F(e,32))-intercept)*12/b for e,b,v,_ in rows if b)
    return dict(intercept=str(intercept),weight=str(t),slope=str(slope),zero_edges_max=max(e for e,b,v,w in rows if b==0),den=den,rows=rows)

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--save',action='store_true');opts=parser.parse_args()
    t=time.process_time(); w=time.monotonic(); rows,den=profiles(); result=solve(rows,den)
    from seven import counts
    for e,b,v,word in rows:
        assert word.bit_count()==e and counts(word,4)[1]==b
    dest=HERE/'four.json'
    if opts.save: dest.write_text(json.dumps(result,indent=1)+'\n')
    assert result==json.loads(dest.read_bytes())
    usage=resource.getrusage(resource.RUSAGE_CHILDREN)
    print({k:v for k,v in result.items() if k!='rows'})
    print(float(F(result['intercept'])),float(F(result['slope'])),time.process_time()-t+usage.ru_utime+usage.ru_stime,time.monotonic()-w,usage.ru_maxrss)
