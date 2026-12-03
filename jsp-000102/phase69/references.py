"""Refresh the recorded primary-source GitHub heads without authentication."""
from datetime import datetime,timezone
from pathlib import Path
from urllib.request import Request,urlopen
import json
def fetch(path):
    q=Request('https://api.github.com/'+path,headers={'User-Agent':'finite-hypercube-research'})
    with urlopen(q,timeout=30) as response:return json.load(response)
def run():
    d={}
    for repo in ['zhelizhou/hypercube-c4','lisresearchgroup/math-rsi','minamominamoto/c4free-hypercube','juw12/open-problems-lab']:
        r=fetch('repos/'+repo+'/commits?per_page=1')[0];d[repo]=[r['sha'],r['commit']['committer']['date']]
        if repo=='zhelizhou/hypercube-c4':d['authors_head_note']=r['commit']['message']
    d['mathrsi_v6']=fetch('repos/lisresearchgroup/math-rsi/commits/v6')['sha']
    d['reviewed_at_utc']=datetime.now(timezone.utc).isoformat(timespec='seconds')
    d['arxiv']='https://arxiv.org/abs/2611.27284v2';d['arxiv_v2_date']='2026-11-29'
    d['arxiv_v2_utc']='2026-11-29T12:49:56Z'
    d['archive']='https://github.com/lisresearchgroup/math-rsi/tree/v6/plugins/hypercube-extremal/archive/q8-683'
    d['witness_commit']='918025df85b509c4311675e0d1ba65f26f23d98d'
    path=Path(__file__).resolve().with_name('sources.json')
    path.write_text(json.dumps(d,indent=1)+'\n')
if __name__=='__main__':run()
