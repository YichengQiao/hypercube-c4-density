from audit import *
import start,roll,physical,positive
sys.path.insert(0,str(HERE/'pair'))
import geometry
def work(t,m):
    prepare(t)
    if m==7:geometry.prep(t)
    ds,aa=family(m);roll.HERE=ds
    for a in aa:
        if m==5:start.start(t,a)
        else:geometry.work(t,a)
        roll.roll(t,a)
    physical.run(t,m,aa)
def main():
    if not __debug__ or sys.argv[1:]not in ([],['--summary'],['--sample'],['--nested'],['--pair']):raise SystemExit(2)
    opt=sys.argv[1:] or ['']
    for m in (5,7):
        rows,retries=summary(m)
        for a,counts,g,d in rows:print(m,a,counts,g,d,flush=True)
        print('totals',m,[sum(s[j]for a,s,g,d in rows)for j in range(6)],
              sum(g+d for a,s,g,d in rows),flush=True)
    if opt==['--summary']:return
    if opt==['--sample']:
        with tempfile.TemporaryDirectory()as tmp:check(Path(tmp))
        return
    for m,tag in ((5,'--nested'),(7,'--pair')):
        if opt[0] in ('',tag):
            with tempfile.TemporaryDirectory()as tmp:work(Path(tmp),m)
if __name__=='__main__':main()
