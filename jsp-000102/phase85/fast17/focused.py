from adaptive import *
seq=[[90000,19,1,0],[160000,21,1,0],[420000,21,1,4],[800000,23,1,4]]
if __name__=='__main__':
    v=int(sys.argv[2]);q,dt=run(Path(sys.argv[1]),v,seq)
    save('focus'+str(v),dict(checked=q,cpu=dt))
