"""Makes ../fig-scan.tex and ../tab-scan.tex from scan.csv."""
import csv,math
R=[{k:float(v) if k=='drift' else int(v) for k,v in r.items()} for r in csv.DictReader(open('scan.csv'))]
def wilson(k,n,z=1.96):
    p=k/n;d=1+z*z/n;c=(p+z*z/2/n)/d;h=z*math.sqrt(p*(1-p)/n+z*z/4/n/n)/d
    return max(0,c-h),min(1,c+h)
S={8:('ink','circle'),16:('warm','diamond'),32:('gray!70!black','rectangle')}
X=lambda r:(r-1)*44; Y=lambda p:p*100*8
main=[r for r in R if r['stages']==80 and r['drift']==0]
o=[r'\begin{tikzpicture}[x=1mm,y=1mm,every node/.style={font=\footnotesize}]']
for p in range(0,7): o.append(rf'\draw[gray!25] (0,{p*8})--(106,{p*8}); \node[left] at (0,{p*8}) {{{p}\%}};')
o.append(r'\draw[->] (0,0)--(110,0); \draw[->] (0,0)--(0,52);')
for t in (1,1.5,2,2.5,3,3.4): o.append(rf'\draw ({X(t):.1f},0)--({X(t):.1f},-1) node[below] {{${t:g}$}};')
o.append(r'\node at (55,-9) {room on the ring, in full homes};')
for i,(Q,(c,m)) in enumerate(S.items()):
    P=sorted((r['ring']/5/Q,r['never'],r['runs']) for r in main if r['Q']==Q and r['rule']==0 and r['ring']/5/Q<3.5)
    o.append(rf'\draw[{c},thick] '+'--'.join(f'({X(x):.2f},{Y(k/n):.2f})' for x,k,n in P)+';')
    for x,k,n in P:
        a,b=wilson(k,n); o.append(rf'\draw[{c}] ({X(x):.2f},{Y(a):.2f})--({X(x):.2f},{Y(b):.2f}); \node[{m},fill={c},inner sep=1.1pt] at ({X(x):.2f},{Y(k/n):.2f}) {{}};')
    o.append(rf'\node[{m},fill={c},inner sep=1.3pt] at (80,{46-5*i}) {{}}; \node[right] at (81,{46-5*i}) {{$Q={Q}$}};')
o.append(r'\end{tikzpicture}'); open('../fig-scan.tex','w').write('\n'.join(o)+'\n')
rooms=sorted({r['ring']/5/r['Q'] for r in main})
t=[r'\begin{tabular}{@{}rrrr@{}}',r'\toprule',r'Room & $Q=8$ & $Q=16$ & $Q=32$\\',r'\midrule']
for x in rooms:
    c=[]
    for Q in S:
        r=next(r for r in main if r['Q']==Q and r['rule']==0 and abs(r['ring']/5/Q-x)<1e-9)
        c.append(f"{100*r['never']/r['runs']:.2f}\\%" if r['never'] else '0')
    t.append(f'{x:g} & '+' & '.join(c)+r'\\')
n={Q:next(r['runs'] for r in main if r['Q']==Q) for Q in S}
t+= [r'\midrule','runs each & '+' & '.join(f'{v:,}'.replace(',','{,}') for v in n.values())+r'\\',r'\bottomrule',r'\end{tabular}']
open('../tab-scan.tex','w').write('\n'.join(t)+'\n')
for r in R:
    if r['rule']==1 and r['never']: print('changed rule',r)
print('changed rule runs',sum(r['runs'] for r in R if r['rule']==1))
for r in R:
    if r not in main or r['drift']: print(r,100*r['never']/r['runs'],[round(100*v,2) for v in wilson(r['never'],r['runs'])])
