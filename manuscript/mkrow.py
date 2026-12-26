# Draws the repeating row of homes from the computed model (lock.json).
import json,sys
d=json.load(open(sys.argv[1])); n=d['n']; h=d['hist']; sp=d['d']; L=d['L']; A=d['A']
W=118.0; H=62.0; cw=W/n; rows=len(h); rh=H/rows
out=['\\begin{tikzpicture}[x=1mm,y=1mm]']
def runs(row):
    r=[];s=0
    for x in range(1,n+1):
        if x==n or row[x][1]!=row[s][1]: r.append((s,x,row[s][1])); s=x
    return r
# merge equal boundaries over successive rows
polys={}
for t,row in enumerate(h):
    for a,b,c in runs(row):
        k=(c//sp)%5
        col=['ink!75','ink!25','ink!55','ink!10','ink!40'][k]
        out.append(f'\\fill[{col}] ({a*cw:.3f},{t*rh:.3f}) rectangle ({b*cw:.3f},{(t+1)*rh+0.02:.3f});')
for i,(t,bits,right) in enumerate(d['marks']):
    out.append(f'\\draw[white,line width=0.3pt] (0,{t*rh:.3f})--({W},{t*rh:.3f});')
    out.append(f'\\node[left,font=\\scriptsize] at (-1,{(t+5.5)*rh:.3f}) {{stage {i+1}}};')
    for c,b in bits.items():
        out.append(f'\\node[font=\\scriptsize,fill=white,inner sep=0.8pt] at ({(int(c)+0.5)*cw+(2.2 if int(c)==0 else 0):.3f},{(t+5.5)*rh:.3f}) {{{int(b)}}};')
out.append(f'\\draw ({0},{0}) rectangle ({W},{H});')
out.append(f'\\draw[->] ({W+3},0)--({W+3},{H}) node[midway,right,font=\\footnotesize]{{time}};')
out.append('\\end{tikzpicture}')
open('fig-row.tex','w').write('\n'.join(out))
print(rows,d['marks'])
