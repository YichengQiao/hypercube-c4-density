"""Score buckets in place; retain potentially repeated placements for nonzero gaps."""
import pay
def source():
 s=pay.source().decode()
 a=s.index('    for(auto&row:bank)',s.index('    int changes='))
 b=s.index('    for(auto&row:cap)',a)
 s=s[:a]+s[b:]
 a=s.index(' for(auto&row:bank)for(auto&v:row)sort(v.begin(),')
 b=s.index(' double setup=',a)
 s=s[:a]+''' for(auto&row:bank)for(int j=0;j<nb;j++){
     auto&v=row[j];if(v.empty())continue;
     if(!eps[j]){
         v.erase(unique(v.begin(),v.end(),[](auto&x,auto&y){return x.g==y.g;}),v.end());
         continue;
     }
     // Counts determine the end of each score interval. Moving a
     // misplaced object consumes the next empty slot of its interval.
     int cur[17]={},end[17]={};for(auto &x:v)end[x.score]++;
     for(int i=1;i<=16;i++)end[i]+=(cur[i]=end[i-1]);
     for(int i=0;i<=16;i++)while(cur[i]<end[i]){
         int j=v[cur[i]].score;
         if(j==i)cur[i]++;
         else {assert(cur[j]<end[j]);swap(v[cur[i]],v[cur[j]++]);}
     }
     assert(is_sorted(v.begin(),v.end(),[](auto&u,auto&z){return u.score<z.score;}));
 }
''' + s[b:]
 assert s.count('maxscore=initial;break;')==1
 return s.replace('maxscore=initial;break;','maxscore=max(maxscore,43-u.score-t.L[o^1]-t.L[o^2]);break;').encode()
