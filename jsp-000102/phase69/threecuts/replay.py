"""Full replay from triple count tables to the two terminal proof banks."""
import argparse, json, resource, sys
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent))
from checks import execute
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--receipt',type=Path)
    a=p.parse_args()
    jobs=['trial','parity','near247','geometry247','audit_base','audit_marked','solve247','control247','bundle']
    commands=[('triple','threecuts/'+name+'.py') for name in jobs]+[('residual','three246/replay.py')]
    runs=[execute(cmd,D.parent,None) for cmd in commands]
    report=dict(total_cpu_s=round(sum(v['cpu_s'] for v in runs),3),
                sum_wall_s=round(sum(v['wall_s'] for v in runs),3),
                peak_child_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,steps=runs)
    print(len(runs),'checks passed;',report['total_cpu_s'],'CPU seconds')
    if a.receipt:a.receipt.write_text(json.dumps(report,indent=1)+'\n')
if __name__=='__main__':main()
