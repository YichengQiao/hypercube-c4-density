from pathlib import Path
import urllib.request as U, datetime, json, concurrent.futures as C
D=Path(__file__).resolve().parent
b=json.loads((D.parent/"phase81/sources.json").read_bytes())
def one(row):
    r,_=row
    q=U.Request("https://api.github.com/repos/"+r+"/commits/HEAD",headers={'User-Agent':'research-q8'})
    with U.urlopen(q,timeout=35) as h:v=json.load(h)
    return [r,v["sha"],v["commit"]["committer"]["date"],v["sha"]==b[r][0]]
with C.ThreadPoolExecutor(4)as p:
    heads=list(p.map(one,b['latest_head_checks']))
print(json.dumps(dict(checked_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),heads=heads),indent=2))
