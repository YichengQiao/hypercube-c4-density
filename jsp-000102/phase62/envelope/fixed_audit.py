"""Independent three-exception enumeration via multisets of seven incidence columns.

No input, generated table, orbit code or geometry is imported from the primary enumeration.
The worker fixes the exceptions before extending the downset, and counts physical vertices
in all four cells of each pair. The optional JSON records fixed integer results only.
"""
from collections import Counter
from itertools import combinations_with_replacement, permutations
from math import comb, factorial, prod
from pathlib import Path
import argparse, json, resource, subprocess, tempfile, time

P=Path(__file__).resolve().parent
def families(n):
    patterns=range(1<<n)
    # An integer with base-8 digits sums the incidences in each of the n rows.
    codes=[sum(((u>>i)&1)<<(3*i) for i in range(n)) for u in patterns]
    mask4=4*sum(1<<(3*i) for i in range(n))
    row_maps=[[sum(((u>>i)&1)<<p[i] for i in range(n)) for u in patterns] for p in permutations(range(n))]
    result=[];total=0
    for cols in combinations_with_replacement(patterns,7):
        if sum(codes[u] for u in cols)!=mask4:continue
        rr=[sum(((u>>i)&1)<<j for j,u in enumerate(cols)) for i in range(n)]
        if len(set(rr))<n:continue
        images=[tuple(sorted(m[u] for u in cols)) for m in row_maps]
        if min(images)!=cols:continue
        # Each row automorphism can match columns in product_s count[s]! ways.
        aut=images.count(cols)*prod(factorial(v) for v in Counter(cols).values())
        assert factorial(7)%aut==0
        size=factorial(7)//aut
        result.append((tuple(sorted(rr)),size));total+=size
    assert total==comb(35,n) and len(result)==len(set(r[0] for r in result))
    return result

WORKER=r'''
#include <array>
#include <bit>
#include <iostream>
#include <vector>
#include <algorithm>
using namespace std;
using Row=array<int,84>;
int indexer[128][21],price[128],admissible[33];
long long tested=0,live=0,ideal_no=0;
long long binom(int n,int k){if(k<0||k>n)return 0;long long b=1;for(int i=1;i<=k;i++)b=b*(n-i+1)/i;return b;}
void put(Row& row,int x,int sign){for(auto a:indexer[x])row[a]+=sign;}
void extend(const vector<int>& optional,int at,int remaining,Row& row){
    if(remaining==0){
        tested++;
        for(int p=0;p<84;p+=4){
            int c=0;
            for(int j=p;j<p+4;j++)c+=admissible[row[j]];
            if(c<513)return;
        }
        live++;return;
    }
    for(int k=at;k<=int(optional.size())-remaining;k++){
        int x=optional[k];put(row,x,1);
        extend(optional,k+1,remaining-1,row);
        put(row,x,-1);
    }
}
int main(){
    int av[]={21,15,11,9,9,11,15,21};
    for(int x=0;x<128;x++){
        price[x]=av[popcount((unsigned)x)];int n=0;
        for(int i=0;i<7;i++)for(int j=i+1;j<7;j++){
            int position=((x>>i)&1)+2*((x>>j)&1);
            indexer[x][n]=4*n+position;n++;
        }
    }
    // A 5-cube between the two horizontal shores has 32 crossing sites, 80 projected edges.
    for(int missing=0;missing<=32;missing++)admissible[missing]=min({132,2*56+32-missing,80+5*missing+32-missing});
    int n;
    while(cin>>n){
        vector<int> four(n);for(auto& q:four)cin>>q;
        vector<int> staticSet,optional,universe;
        Row init{};
        for(int x=0;x<128;x++){
            int wt=popcount((unsigned)x);
            bool selected4=find(four.begin(),four.end(),x)!=four.end();
            if(wt>3&&!selected4)continue;
            universe.push_back(x);
            if(wt==3 && none_of(four.begin(),four.end(),[&](int q){return (q|x)==q;})){
                optional.push_back(x);
            }else{staticSet.push_back(x);put(init,x,1);}
        }
        int left=43-int(staticSet.size());tested=live=0;ideal_no=binom(optional.size(),left);
        if(ideal_no>0){
          // Select the extra points first. An extra of optional rank three must then enter D.
          for(int a:universe)for(int b:universe)if(a<b)for(int c:universe)if(b<c){
              if(price[a]+price[b]+price[c]<63-6*n)continue;
              Row row=init;int slots=left;vector<int> other;
              for(int x:optional)if(x==a||x==b||x==c){slots--;put(row,x,1);}else other.push_back(x);
              for(int x:{a,b,c})put(row,x,-1);
              if(slots>=0)extend(other,0,slots,row);
          }
        }
        cout<<ideal_no<<' '<<tested<<' '<<live<<'\n';
    }
}
'''

def main(record):
    start=time.monotonic();fam={k:families(k) for k in (2,3,4)}
    allrows=[(k,q,w) for k in fam for q,w in fam[k]]
    payload=''.join(' '.join(map(str,(k,*f)))+'\n' for k,f,_ in allrows)
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp);src=path/'verify.cpp';exe=path/'verify'
        src.write_text(WORKER)
        subprocess.run(['g++','-std=c++20','-O3',str(src),'-o',str(exe)],check=True)
        answer=[list(map(int,r.split())) for r in subprocess.check_output([str(exe)],input=payload.encode()).splitlines()]
    assert len(answer)==len(allrows)
    result={}
    for k in fam:
        rows=[(w,o) for (n,q,w),o in zip(allrows,answer) if n==k]
        totals=[sum(a[i] for w,a in rows) for i in range(3)]
        labelled=[sum(w*a[i] for w,a in rows) for i in range(3)]
        assert totals[-1]==0
        result[str(k)]=dict(orbit_count=len(rows),labelled_families=sum(w for w,a in rows),
                            representatives_with_ideals=sum(a[0]>0 for w,a in rows),
                            ideals_priced_surviving=totals,labelled_ideals_priced_surviving=labelled)
    assert sum(x["ideals_priced_surviving"][1] for x in result.values())==2916690
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    cost=dict(cpu=round(time.process_time()+u.ru_utime+u.ru_stime,3),elapsed=round(time.monotonic()-start,3),
              peak_KiB=max(u.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    target=P/'fixed-audit.json'
    if record:target.write_text(json.dumps(dict(checked=result,cost=cost),indent=2)+'\n')
    else:assert result==json.loads(target.read_bytes())['checked']
    print(result,cost)

def four_support(record):
    """Audit the scopes of the positive multipliers in the eight shared-edge charts."""
    certificates=json.loads((P/'dual.json').read_bytes())
    # Projection rows: two equalities (two signs each), one price, 35 membership rows,
    # and 21 planes with 4 inequalities per cell and 1 whole-plane lower bound.
    inherited=4+1+35+21*(4*4+1)
    slots=[(base,i) for base in range(128) for i in range(7) if not base>>i&1]
    assert inherited==397 and len(slots)==448
    kinds=['projection']*inherited+['edge']*len(slots)+['direction']*14
    for d in range(2,7):
        for _ in range(comb(7,d)*(1<<(7-d))):
            kinds.extend([f'two_shores_Q{d}',f'with_connectors_Q{d+1}'])
    ans={}
    for obj in certificates:
        if obj['exceptions'] is None:continue
        assert obj['fours']==[] and obj['rows']==len(kinds)==4079
        used=Counter()
        for row,weight in obj['terms']:
            assert isinstance(weight,int) and weight>0
            used[kinds[row]]+=1
        assert set(used)<={'projection','edge','direction','two_shores_Q2','two_shores_Q3','two_shores_Q6'}
        ans[','.join(map(str,obj['exceptions']))]=dict(sorted(used.items()))
    assert len(ans)==8 and sum('edge' in r for r in ans.values())==5
    target=P/'fixed-four-support.json'
    if record:target.write_text(json.dumps(ans,indent=2)+'\n')
    else:assert json.loads(target.read_bytes())==ans
    print('Shared-edge row support:',ans)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');p.add_argument('--four-support',action='store_true')
    args=p.parse_args()
    if args.four_support:four_support(args.record)
    else:main(args.record)
