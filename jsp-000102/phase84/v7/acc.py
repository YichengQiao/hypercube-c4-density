"""Replace the 8-way square truth loop by a lookup over its identical inputs."""
def table(s):
   i=s.index("                int both=15")
   j=s.index("                if(mg==-5)",i)
   body=s[i:j].replace("f.S","S").replace("opts[j]","yesfull")
   pre="""
struct Reply{int both,either,mg,mo;};
Reply cube[16][16][16][2][2];
void prepTruth(){
    for(int S=0;S<16;S++)for(int yes=0;yes<16;yes++)for(int no=0;no<16;no++)
    for(int yesfull=0;yesfull<2;yesfull++)for(int left=0;left<2;left++){
    """+body+"""
      cube[S][yes][no][yesfull][left]={both,either,mg,mo};
    }
}
"""
   s=s[:i]+"""                auto [both,either,mg,mo]=cube[f.S][yes][no][opts[j]][left>0];
"""+s[j:]
   s=s.replace('struct Case{',pre+'struct Case{')
   s=s.replace('int all=stoi','prepTruth();int all=stoi')
   s=s.replace('if((both>>a&1)||!(either>>a&1))','if(!((yes|no)>>a&1) && ((both>>a&1)||!(either>>a&1)))')
   return s
