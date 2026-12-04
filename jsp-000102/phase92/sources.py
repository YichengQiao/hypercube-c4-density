"""Compare the previous four repository refs on the GitHub public API."""
import json,datetime,urllib.request as u,sys
from pathlib import Path
d=Path(__file__).resolve().parent
z=[]
for name,sha,*_ in json.loads((d.parent/'phase91/sources.json').read_bytes())['heads']:
  if _[-1]!='HEAD':continue
  for ref in (('HEAD','v6') if name.endswith('math-rsi') else ('HEAD',)):
    url=f'https://api.github.com/repos/{name}/commits/{ref}'
    rq=u.Request(url,headers={'User-Agent':'cube8-research'})
    with u.urlopen(rq,timeout=40)as r:p=json.load(r)
    z.append([name,p['sha'],p['commit']['committer']['date'],p['sha']==sha if ref=='HEAD' else None,ref])
s=json.dumps(dict(checked_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),heads=z),indent=2)
if '--record'in sys.argv:(d/'sources.json').write_bytes((s+'\n').encode())
print(s)
