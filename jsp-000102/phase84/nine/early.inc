   if(!ok)continue;
   // Restoring the star at any switch site removes the incident additions.
   // The dangerous full squares have exactly one far addition and all
   // other toggles are incident deletions.
   for(int stars:stars0){
     int mstar=stars&m, astar=stars&~m;
     int gain=pc(mstar)-pc(astar);
     if(gain<0)continue;
     unsigned can=touched[mstar]&par[m]&~touched[m^mstar];
     int danger=0;
     while(can){
       int slots=fs[countr_zero(can)];can&=can-1;
       if(!(slots&astar)&&pc(slots&~m)==1)danger|=slots&~m;
     }
     if(pc(danger)<=gain){ok=false;break;}
   }
   if(!ok)continue;
