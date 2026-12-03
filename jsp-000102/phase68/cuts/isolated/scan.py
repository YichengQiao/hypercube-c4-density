"""Enumerate all 56-edge distant layers and independently certify the minimum matching."""
import argparse,collections,gzip,hashlib,itertools,json,resource,subprocess,tempfile,time
from pathlib import Path
D=Path(__file__).resolve().parent
J=D.parents[2]
def cpu():
    c=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+c.ru_utime+c.ru_stime
axes=[1<<i for i in range(5)]
E=[(x,x^b) for b in axes for x in range(32) if not x&b]
P=[(x,y) for x in range(32) for y in range(x+1,32) if (x^y).bit_count()==1]
def convert(w):return sum(1<<E.index(e) for j,e in enumerate(P) if w>>j&1)
def images(w):
    # The five coordinate transpositions/one-bit translation generators produce the entire group.
    maps=[]
    for t in range(5):
        if t==4:vp=[x^1 for x in range(32)]
        else:vp=[x^(3<<t) if ((x^(x>>1))>>t)&1 else x for x in range(32)]
        perm=[E.index(tuple(sorted((vp[x],vp[y])))) for x,y in E]
        parts=[]
        for k in range(0,80,8):
            a=[0]
            for j in perm[k:k+8]:a.extend([v|(1<<j) for v in a])
            parts.append(a)
        maps.append(parts)
    seen={w};q=[w]
    for x in q:
        for f in maps:
            z=sum(t[(x>>(8*i))&255] for i,t in enumerate(f))
            if z not in seen:seen.add(z);q.append(z)
    return seen
def basis():
    base=J/'phase19/catalogue/five.json'
    rows=json.loads(base.read_bytes())['checked']['classes'] if base.is_file() else json.loads((J/'phase63/nextfaces/high-five.json').read_bytes())
    reps=[(w,n) for e,w,n in rows if e==56];allfar=set()
    assert len(reps)==11
    for w,n in reps:
        orbit=images(w);assert len(orbit)==n and not orbit&allfar;allfar|=orbit
    assert len(allfar)==10160
    return sorted(allfar)
def witness(w):
    edges={e for i,e in enumerate(E) if w>>i&1}
    adj=collections.defaultdict(set)
    for u,v in edges:
        if u.bit_count()%2:u,v=v,u
        adj[u].add(v)
    # A second implementation produces an actual matching and a same-sized vertex cover.
    partner={};evens=[u for u in range(32) if u.bit_count()%2==0]
    for e in evens:
        q=[e];prev={e:None};stop=None
        for u in q:
            for v in sorted(adj[u]):
                if v in prev:continue
                prev[v]=u
                if v not in partner:stop=v;break
                prev[partner[v]]=v;q.append(partner[v])
            if stop is not None:break
        while stop is not None:
            u=prev[stop];partner[stop]=u;stop=prev[u]
    seen=set(evens)-set(partner.values());q=list(seen)
    for u in q:
        for v in adj[u]:
            if partner.get(v)==u or v in seen:continue
            seen.add(v);assert v in partner
            z=partner[v]
            if z not in seen:seen.add(z);q.append(z)
    cover=sorted((set(evens)-seen)|(seen-set(evens)))
    match=sorted(sorted((u,v)) for v,u in partner.items())
    assert len(set(partner.values()))==len(cover)==len(match) and all(tuple(e) in edges for e in match)
    assert all(x in cover or y in cover for x,y in edges)
    return dict(matching=match,cover=cover)
def run(save):
    st=cpu();far=basis();base=json.loads((D.parent/'refined.json').read_bytes())['checked']['rows']
    first,=[r for r in base if r['holes']==4]
    a,=[v for v in first['attempts'] if v['status'] is True];fixtures=[(first['mask'],a['boards'])]
    for r in json.loads((D.parent/'parity.json').read_bytes())['checked']:fixtures.append((r['mask'],r['words']))
    actual=[convert(int(w,16)) for _,pair in fixtures for w in pair]
    def chunks(w):return f'{w%2**64} {w>>64}\n'
    data=f'{len(far)} {len(actual)}\n'+''.join(map(chunks,far+actual))+str(int(first['mask'],16))+'\n'
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'match';subprocess.run(['g++','-O3','-std=c++20','-march=native',D/'frontier.cpp','-o',exe],check=True)
        response=subprocess.check_output([exe],input=data.encode()).decode().splitlines()
    rows=[];winning=[]
    for i,word in enumerate(actual):
        typ,idx,mn,*rest=response[i].split();assert typ=='row' and int(idx)==i;mn=int(mn)
        hist=list(map(int,rest[:17]));ids=list(map(int,rest[17:]));assert len(ids)==hist[mn] and sum(hist)==len(far)
        widx=ids[0];cert=witness(word&far[widx]);assert len(cert['matching'])==mn
        rows.append(dict(mask=fixtures[i//2][0],side=i%2,near=hex(word),min_matching=mn,count=len(ids),histogram=hist,
                         example_far_index=widx,example_far=hex(far[widx]),certificate=cert))
        winning.append([fixtures[i//2][0],i%2,[hex(far[j]) for j in ids]])
    color,k,vis,*rest=response[-1].split();assert color=='color'
    sizes={sz:int(n) for sz,n in enumerate(rest) if int(n)}
    assert all(sizes[100-sz]==n for sz,n in sizes.items())
    sums=[[m,rows[2*i]['min_matching']+rows[2*i+1]['min_matching']] for i,(m,_) in enumerate(fixtures)]
    data=dict(far_sorted_sha256=hashlib.sha256(b''.join(x.to_bytes(10,'little') for x in far)).hexdigest(),
        compared=len(far)*len(actual),minima=sums,results=rows,
        four_hole=dict(switches=int(k),dfs_nodes=int(vis),colours=sum(sizes.values()),left_edges={str(k):v for k,v in sizes.items()}))
    blob=(json.dumps(winning,separators=(',',':'))+'\n').encode();f=D/'minimizers.json.gz';dest=D/'scan.json'
    if save:
        f.write_bytes(gzip.compress(blob,mtime=0));dest.write_text(json.dumps(dict(checked=data,cpu_seconds=round(cpu()-st,4)),indent=1)+'\n')
    else:assert json.loads(dest.read_bytes())['checked']==data and gzip.decompress(f.read_bytes())==blob
    print(sums,data['four_hole'],round(cpu()-st,3),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');run(p.parse_args().record)
