auto complete=[&]()->bool{
    if(m<4)return true;
    vector<Link>L;for(int c=0;c<4;c++){gr[0]=ch[c]->g;gr[1]=far[c];L.emplace_back(0,1);}
    for(int k=0;k<4;k++){gr[0]=ch[X[k]]->g;gr[1]=ch[Y[k]]->g;L.emplace_back(0,1);}
    auto check=[&](auto&self,array<U,8>ban)->bool{
         if(++count>limit)return true;
         Mask b[8]; int slack[3]={-85,-38,-40},owner[8]={0,0,0,0,1,1,2,2};
         for(int k=0;k<8;k++){b[k]=L[k].match(ban[k]);slack[owner[k]]+=b[k].cap;}
         if(*min_element(slack,slack+3)<0)return false;
         int row[4],rank=5;U point=0;
         for(int k=0;k<=4;k++){
            int t[4]={4,5,6,7},n=4;U poss=-1u;
            if(k<4){n=3;t[0]=X[k];t[1]=Y[k];t[2]=4+k;poss=link[k];}
            for(int a=0;a<n;a++)poss&=~ban[t[a]];
            for(;poss;poss&=poss-1){
                int temp[4],num=0;U z=poss&-poss;
                for(int a=0;a<n;a++)if(slack[owner[t[a]]]||!(z&b[t[a]].force))temp[num++]=t[a];
                if(num==0)return false;
                if(num<rank){rank=num;point=z;copy(temp,temp+num,row);}
            }
         }
         if(rank==5)return true;
         for(int k=0;k<rank;k++){auto next=ban;next[row[k]]|=point;if(self(self,next))return true;}
         return false;
    };
    return check(check,{});
  };
