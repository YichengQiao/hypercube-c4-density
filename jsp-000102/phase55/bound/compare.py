"""Compare rational clipping constants, holding all published flag weights fixed."""
from terminal import F, inputs, terminal
A0=F(3377249640394590,7)
data=inputs()
for a in [A0]+[F(i*10**12) for i in [300,350,375,400,425,440,450,455,460,465,470,472,474,476,478,480,482,484,490]]:
    try:
        row=terminal(a,data)
    except AssertionError:
        print(a,"outside verified range",flush=True)
        continue
    print(a,float(F(row["G"])/10**12),row["upward18"],float(F(row["gain_vs_54"])),flush=True)
