int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);G g[2];W h;
 while(cin.read((char*)&h,8)){
   cin.read((char*)g,48);assert(cin);
   auto emit=[&](W z){g[0][5]=z;g[1][5]=z>>32;cout.write((char*)&h,8).write((char*)g,48);};
   W stated=g[0][5]|(W(g[1][5])<<32);
   if(popcount(stated)>=20){emit(stated);continue;}
   G c;for(int i=0;i<5;i++){
       U x=g[0][i],y=g[1][i];c[i]=(x&(x>>16)&65535u)|((y&(y>>16))<<16);
   }
   c[5]=~(U(h)|U(h>>32));c=base.push(c);
   W open=Graph(c).exposed(~0ull);int a=(64+popcount(open))/2;assert(a>=38&&a<=40);
   vector<W> options=a==38? vector<W>{force(c,open)}:forests(c,6);
   set<W>keep;
   for(W z:options){
     W w=stated,sh=z;
     auto map=[](int k){return (k&31)+32*(1^(k>>5)^(popcount(U(k&31))&1));};
     for(W p=z;p;p&=p-1)w|=1ull<<map(countr_zero(p));
     for(W p=stated;p;p&=p-1)sh|=1ull<<map(countr_zero(p));
     if(popcount(w)<=38&&!(sh&hood<0,1,2,3,4,5>(c,sh)))keep.insert(w);
   }
   for(auto u:keep)emit(u);
 }
 assert(cin.eof()&&cin.gcount()==0);
}
