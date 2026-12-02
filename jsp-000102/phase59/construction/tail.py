"""Finish the one-deletion shore sweep, reusing only integer inequalities."""
from finish import *
def main():
    start=time.monotonic()
    d=json.loads(gzip.decompress((HERE/'refinement.json.gz').read_bytes()))['checked']
    result=[]
    for row in d['rows']:
        if not row['open']:continue
        fixed,free,R=inputs(row['side'],row['index'])
        params=shore_options(R);where=params[3]
        pending=set(row['open']); unpriced=set()
        certs=[]
        for it in range(500):
            if not pending-unpriced:break
            k=min(pending-unpriced)
            C=where(k);allow,y=optimize_fixed(fixed,C)
            b=bounds(fixed,params,y)
            pending={p for p in pending if int(b[p])>=299*D}
            certs.append([k,y])
            if k in pending:unpriced.add(k)
        print(row['side'],row['index'],len(row['open']),'->',len(pending),'cuts',len(certs),flush=True)
        result.append(dict(side=row['side'],index=row['index'],certificates=certs,open=sorted(pending)))
    log=dict(checked=result,cpu=time.process_time(),wall=time.monotonic()-start,peak_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    (HERE/'tail.json.gz').write_bytes(gzip.compress(json.dumps(log,separators=(',',':')).encode(),mtime=0))
    print(log['cpu'],log['wall'],log['peak_KiB'])
if __name__=='__main__':main()
