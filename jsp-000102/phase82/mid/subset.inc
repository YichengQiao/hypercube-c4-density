        if(k==(17-crossing)/2 && lower_faces>=24){
            // k+|H|>=17 and |H|<=k+crossing imply |H|=17-k.
            // Every lower edge belongs to H. Try ALL subsets.
            cout<<"upper "<<k<<" "<<group.size()<<" -1"<<endl;
            for(const auto& [key,board]:group){
                const V& H=board.h;
                assert(int(H.size())==17-k);
                Profile up=label(H).axes;
                for(unsigned mask=1;mask<(1u<<H.size());mask++){
                    if(popcount(mask)!=k)continue;
                    V A;Profile dir=up;
                    for(int z=0;z<int(H.size());z++)if(mask>>z&1)A.push_back(H[z]);else ++dir[H[z]%8];
                    auto down=label(A).axes;
                    if(accumulate(down.begin(),down.end(),0)!=2*lower_faces)continue;
                    ++joins;bool ok=true;for(int q=0;q<7;q++)if(dir[q]+down[q]<crossing)ok=false;
                    if(!ok)continue;
                    ++minimum;V T=original(A,H,{});
                    if(bestcut(T,0,15)<=15){++reduced;continue;}
                    out.insert(Canon::canonical(T));++remaining;
                }
            }
            continue;
        }
