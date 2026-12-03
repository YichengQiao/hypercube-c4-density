// Normalize a labelled far chamber under isometries fixing heavy.
int main(int ac,char**av){
 V p{0,1,2,3,4};do{for(int k=0;k<32;k++)ops.emplace_back(p,k);}while(next_permutation(p.begin(),p.end()-1));
 set<G> far;G a;
 while(cin>>a[0]){for(int i=1;i<5;i++)cin>>a[i];
    G z=a;int t=0;
    for(int j=0;j<768;j++){G w=ops[j].apply(a);if(w<z){z=w;t=j;}}
    far.insert(z);for(auto v:z)cout<<v<<" ";for(auto v:ops[t].p)cout<<v<<" ";cout<<ops[t].k<<"\n";
 }
 cout.flush();
 cerr<<far.size()<<" roots"<<endl;
 gap=atoi(av[1]);
 for(U h=1;h<65536;h++)if(popcount(h)>=2&&popcount(h)<=4)lessChart(h);
 cerr<<small.size()<<" near"<<endl;
 map<V,long> ct;
 for(auto s:small){V q=spec(s);sort(q.begin(),q.begin()+4);ct[q]++;}
 for(auto[q,n]:ct){for(auto v:q)cerr<<v<<" ";cerr<<n<<endl;}
 if(gap==2)for(auto[q,n]:ct){for(auto v:q)cout<<v<<" ";cout<<n<<endl;}
 if(ac==2)return 0;
 for(auto F:far){
    vector<Graph> GS;map<V,int> z;
    // Expand far instead of near, charge best matching per aligned quota.
    for(auto&m:ops)GS.push_back(graph(m.apply(F)));
    for(auto N:small){
        Graph M=graph(N);V q=spec(N);
        for(int i=0;i<768;i+=32){
          V a;for(int k=0;k<5;k++)a[k]=q[ops[i].p[k]];
          auto &b=z[a];for(int j=i;j<i+32;j++){
            int n=bound(M,GS[j]);b=max(b,n);
          }
        }
    }
    for(auto[q,n]:z){for(auto v:F)cout<<v<<" ";for(auto v:q)cout<<v<<" ";cout<<n<<"\n";}
 }
}
