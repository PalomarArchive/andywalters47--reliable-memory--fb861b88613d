"""The simulations of Section 6. Usage: cc -O2 -o fresh fresh.c; python3 scan.py [processes] > scan.csv
Each line of the output: Q, ring size, stages, rule (0 printed, 1 changed), repaired side (1), runs, seed, drift, runs in which no home was ever full."""
import re,subprocess,sys
from concurrent.futures import ThreadPoolExecutor
runs={8:20000,16:10000,32:4000}
jobs=[]
for Q in runs:                                        # the scan of the ring size
    for tenths in [100,120,140,150,160,170,175,180,190,195,200,220,250,300,340,500,1000]:
        n=tenths*5*Q//100
        for rule in (0,1): jobs.append((Q,n,80,rule,1,runs[Q],1000*Q+n,0))
for Q,stages,r in [(8,20,20000),(8,320,20000),(16,20,10000),(16,320,10000),(32,20,4000),(32,320,4000)]:   # the time
    for rule in (0,1): jobs.append((Q,17*Q//2,stages,rule,1,r,stages,0))
for d in (.02,.1):                                    # speeds which vary
    for n in (68,72): jobs.append((8,n,80,0,1,20000,7,d))
for stages in (20,80):                                # ten further seeds for the changed rule
    for seed in range(1,11): jobs.append((8,68,stages,1,1,10000,seed,0))
def go(j):
    out=subprocess.run(['./fresh',*map(str,j)],capture_output=True,text=True,check=True).stdout
    return j,int(re.search(r'never_count=(\d+)',out)[1])
print('Q,ring,stages,rule,side,runs,seed,drift,never')
with ThreadPoolExecutor(int(sys.argv[1]) if len(sys.argv)>1 else 4) as p:
    for j,k in p.map(go,jobs): print(*j,k,sep=',',flush=True)
