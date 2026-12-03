"""Remove precisely the native matched-cell refutation from the previously locked ledger."""
from common import *
def run(save):
    begin=cost();main=json.loads((HERE/'summary.json').read_bytes())['checked']
    raw=gzip.decompress((HERE/'remaining.txt.gz').read_bytes());assert hashlib.sha256(raw).hexdigest()==main['remaining_sha256']
    pre=[l.split() for l in raw.splitlines()]
    cuts=json.loads((HERE/'force4.json').read_bytes())['checked']
    rep=json.loads((HERE/'deeper4.json').read_bytes())['checked']
    assert set(cuts['closed'])<=set(rep['closed']) and rep['closed']==[536452]
    targeted={j for j,*_ in json.loads((HERE/'pairs4.json').read_bytes())['checked']['rows']}
    assert targeted=={int(j) for root,j,ms,n,g in pre if int(g)==4}
    lost={int(j) for j in rep['closed']};new=[r for r in pre if int(r[1]) not in lost];cut=[r for r in pre if int(r[1]) in lost]
    assert len(cut)==1 and int(cut[0][3])==1 and int(cut[0][4])==4
    c=b''.join(b' '.join(r)+b'\n' for r in new);path=HERE/'remaining-after4.txt.gz'
    if save:path.write_bytes(gzip.compress(c,mtime=0))
    else:assert gzip.decompress(path.read_bytes())==c
    def dist(z):return [[g,sum(int(r[4])==g for r in z),sum(int(r[3]) for r in z if int(r[4])==g)] for g in range(5)]
    ck=dict(removed=[x.decode() for x in cut[0]],inputs=dist(pre),remaining_orbits=len(new),remaining_labels=sum(int(r[3]) for r in new),
        by_slack=dist(new),remaining_sha256=hashlib.sha256(c).hexdigest())
    assert (ck['remaining_orbits'],ck['remaining_labels'])==(1865,3708)
    commit('after4',ck,begin,save);print(ck,meter(begin),flush=True)
if __name__=='__main__':run('--record' in sys.argv)
