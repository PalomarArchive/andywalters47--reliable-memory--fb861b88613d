import re,os,sys
# Usage: python3 names.py <folder of the Lean release> [-v]. Lists the cited names which are not declared there.
R=next((a for a in sys.argv[1:] if not a.startswith('-')),'../release')
decl={}
pat=re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|unsafe|partial)\s+)*(theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque|alias)\s+([^\s:({\[]+)')
fld=re.compile(r'^\s+([A-Za-z_][\w\']*)\s*(?:[({\[].*)?:')
files=[]
for d,ds,fs in os.walk(R):
    if '/.lake' in d: continue
    files+=[os.path.join(d,f) for f in fs if f.endswith('.lean')]
for p in files:
    st=[];instruct=None
    for i,l in enumerate(open(p,encoding='utf8'),1):
        m=re.match(r'^\s*namespace\s+(\S+)',l)
        if m: st.append(('n',m[1])); continue
        m=re.match(r'^\s*(?:noncomputable\s+)?section\b\s*(\S*)',l)
        if m: st.append(('s',m[1])); continue
        m=re.match(r'^\s*end\b\s*(\S*)\s*$',l)
        if m and st: st.pop(); instruct=None; continue
        m=pat.match(l)
        if m:
            ns='.'.join(x for t,x in st if t=='n')
            n=m[2]; full=n[7:] if n.startswith('_root_.') else (ns+'.'+n if ns else n)
            decl.setdefault(full,[]).append((os.path.relpath(p,R),i))
            instruct=full if m[1] in('structure','class') else None
            continue
        if instruct:
            m=fld.match(l)
            if m: decl.setdefault(instruct+'.'+m[1],[]).append((os.path.relpath(p,R),i))
suf={}
for f in decl:
    parts=f.split('.')
    for k in range(len(parts)): suf.setdefault('.'.join(parts[k:]),set()).add(f)
used={}
T=os.path.dirname(os.path.abspath(__file__))
for f in sorted(os.listdir(T)):
    if f.endswith('.tex') and f!='main.tex':
        for i,l in enumerate(open(os.path.join(T,f)),1):
            for m in re.finditer(r'\\(lean|texttt)\{((?:[^{}\\]|\\_|\\ )*)\}',l):
                used.setdefault((m[1],m[2].replace('\\_','_').strip()),[]).append(f'{f}:{i}')
for (k,n),w in sorted(used.items(),key=lambda x:x[1]):
    hits=suf.get(n,set())
    if k=='texttt' and ('/' in n or n.endswith('.lean') or ' ' in n): 
        q=n.split('*')[0].split('\\')[0]
        ok=os.path.exists(os.path.join(R,n))
        if not ok: print('PATH?',n,w)
        continue
    if not hits: print('MISSING',k,n,w)
    elif len(hits)>1 and '-v' in sys.argv: print('multi',n,sorted(hits)[:5],w)
print(len(decl),'declarations',len(used),'names')
