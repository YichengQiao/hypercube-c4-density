   Short accum(1<<vars.size());
   int half=accum.size()/2;
   for(auto&f:terms){
     unsigned mask=0;
     for(int v:f.var) mask|=1u<<(lower_bound(vars.begin(),vars.end(),v)-vars.begin());
     assert(is_sorted(f.var.begin(),f.var.end()) && (1u<<popcount(mask))==f.val.size());
     for(int i=0;i<half;i++)accum[i]+=f.val[_pext_u32(i,mask)];
   }
   // Each factor and each maximized message is invariant under complement.
   reverse_copy(accum.begin(),accum.begin()+half,accum.begin()+half);
   joined.erase(x);Factor result;result.var.assign(joined.begin(),joined.end());
   result.val.resize(half);
   int delta=1<<b;
   for(int i=0;i<2*half;i+=2*delta)for(int z=0;z<delta;z++){
       auto v=max(accum[i+z],accum[i+z+delta]);
       result.val[i/2+z]=v;
       accum[i+z]=v-accum[i+z];accum[i+z+delta]=v-accum[i+z+delta];
   }
   auto penalty=move(accum);
