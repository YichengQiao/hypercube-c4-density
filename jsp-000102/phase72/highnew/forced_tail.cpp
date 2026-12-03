 long cross=0,gross=0,room=0,unknown=0;nodes=0;
 G u=pack(q[0]),v=pack(q[1]);
 for(auto& [s,gs]:solutions[0]){
    vector<Node> a,b;
    for(auto f:gs)a.emplace_back(f,u);
    for(auto g:solutions[1].at(invert(s)))b.emplace_back(g,v);
    for(auto &x:a)for(auto &y:b){
        cross++;if(x.initial.n+y.initial.n<85)continue;gross++;
        if(matching(x.graph,y.graph,28)>28)continue;room++;
        int k=evaluate(x,y,H,1000);
        if(k==1){for(auto g:{u,v,x.graph,y.graph}){for(auto t:g)cerr<<t<<" ";cerr<<endl;}cerr<<id<<endl;return 1;}
        unknown+=k!=0;
    }
 }
 cout<<id<<" "<<pairs<<" "<<mn<<" "<<best<<" "<<results[0].size()<<" "<<bad<<" "<<cross<<" "<<gross<<" "<<room<<" "<<nodes<<" "<<unknown<<endl;
 }
}
