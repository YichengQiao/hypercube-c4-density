"""Fixture generator for independent pure-kernel RUP exercises on actual hint streams."""
from extract import stream, clauses
from pathlib import Path
import argparse,hashlib,json

def examples(target):
    orig=clauses(stream('401.cnf.gz'))
    db=dict(enumerate(orig,1));proof=[]
    for line in stream('401.lrat.gz').splitlines():
        raw=line.split()
        if raw[1]==b'd':continue
        nums=list(map(int,raw));j=nums.index(0);k,c,h=nums[0],nums[1:j],nums[j+1:-1]
        proof.append((k,c,h));db[k]=c
    chosen=list(range(12))+[max(range(len(proof)),key=lambda i:len(proof[i][2])),len(proof)-1]
    def repr_clause(c):return '['+','.join(map(str,c))+']'
    parts=['import KernelRUP','namespace TraceSamples57','open KernelRUP57',
           'set_option maxRecDepth 30000','set_option maxHeartbeats 2000000']
    summary=[]
    for idx in chosen:
        k,c,h=proof[idx]
        parts.extend([f'def target{k} : Clause := '+repr_clause(c),f'def hints{k} : List Clause := ['+
            ','.join(repr_clause(db[i]) for i in h)+']',
            f'theorem result{k} (v) (s : Satisfies v hints{k}) : Holds v target{k} :=',
            f'  entail _ _ (by decide +kernel) v s',
            f'#print axioms result{k}'])
        summary.append((k,len(c),len(h)))
    parts.append('end TraceSamples57')
    data=('\n'.join(parts)+'\n').encode()
    (target/'TraceSamples.lean').write_bytes(data)
    return {'sample_records':summary,'source_bytes':len(data),'sha256':hashlib.sha256(data).hexdigest()}

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('directory',type=Path)
    print(json.dumps(examples(ap.parse_args().directory),indent=2))

