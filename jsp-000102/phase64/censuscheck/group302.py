from gluing import *
def main(record):
    t=cpu();obj=json.loads((P/"facet302.json").read_bytes());rows=[]
    for tag,ds in [(1,obj["classes"]),(0,obj["rooted_boards"])]:
        for i,g in enumerate(ds):rows.append(" ".join(map(str,[tag,i,*g[:7]])))
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/"group"
        sp.run(["g++","-O3","-march=native","-std=c++20",D/"group302.cpp","-o",exe],check=True,capture_output=True)
        lines=sp.check_output([exe],input=("\n".join(rows)+"\n").encode()).splitlines()
    refs={}
    for line in lines:
        i,n,*ids=map(int,line.split());assert i not in refs and obj["classes"][i][-2:]==[n,len(ids)]
        refs[i]=dict(orbit_size=n,rooted=ids)
    assert sorted(refs)==list(range(20))
    assert sorted(j for row in refs.values() for j in row["rooted"])==list(range(56))
    mass=sum(row["orbit_size"] for row in refs.values());assert mass==430080
    finish("group302",dict(classes=20,labels_fixed_axis38=mass,classes_and_roots=refs),
           dict(cpu_s=round(cpu()-t,4),peak_KiB=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss),record)
    print(20,mass,round(cpu()-t,4))
if __name__=="__main__":main("--record" in sys.argv)
