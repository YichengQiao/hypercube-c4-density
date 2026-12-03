#include "common.hpp"
Data readn(const char*f){
 Data db;for(int &i:db.req)cin>>i;
 ifstream in(f,ios::binary);V s;
 while(in.read((char*)s.data(),24)){
    int n,lo=db.b.size();in.read((char*)&n,4);assert(in&&n>=0);
    db.b.resize(lo+n);
    if(n){in.read((char*)(db.b.data()+lo),24*n);assert(in);db.spec[s]={lo,lo+n};}
 }
 assert(db.b.size()>0&&in.eof());
 return db;
}

