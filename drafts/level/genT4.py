import json,sys
G=int(sys.argv[1]); K=3**(G+2)
tree=json.load(open('ttree%d.json'%G))
def L(t): return [t[1]] if t[0]=='L' else sum((L(c) for c in t[2:]),[])
words=L(tree)
# byte-pair encoding over the word list
syms=[chr(c) for c in range(33,127) if chr(c) not in 'AaBbJjp"\\\'']
seqs=[list(w) for w in words]; rules=[]
for s in syms:
    cnt={}
    for q in seqs:
        for i in range(len(q)-1): cnt[(q[i],q[i+1])]=cnt.get((q[i],q[i+1]),0)+1
    if not cnt: break
    pr,c=max(cnt.items(),key=lambda kv:kv[1])
    if c<4: break
    rules.append((s,pr[0]+pr[1]))
    for q in seqs:
        i=0;out=[]
        while i<len(q):
            if i+1<len(q) and (q[i],q[i+1])==pr: out.append(s);i+=2
            else: out.append(q[i]);i+=1
        q[:]=out
enc=[''.join(q) for q in seqs]
it=iter(enc)
def tm(t):
    if t[0]=='L': return 'L "%s"'%next(it)
    return '(%s %s)'%('T' if t[1]==2 else 'H',' '.join(tm(c) for c in t[2:]))
# split the tree into top-level chunks for separate kernel checks
parts=[]
def cut(t,a,b,depth):
    if depth==0 or t[0]=='L':
        parts.append((t,a,b)); return 'P%d'%(len(parts)-1)
    f=t[1]; kids=[cut(c,f*a,b+i*a,depth-1) for i,c in enumerate(t[2:])]
    return '(%s %s)'%('splitTwo' if f==2 else 'splitThree',' '.join(kids))
D=int(sys.argv[3]) if len(sys.argv)>3 else 3
root=cut(tree,1,3,D)
it=iter(enc); 
# recompute enc mapping in leaf order: parts are in DFS order, matches L order
encs=[]
cnt=[0]
def tm2(t):
    if t[0]=='L':
        s=enc[cnt[0]]; cnt[0]+=1; return '(Cert.leaf "%s")'%s
    return '(%s %s)'%('Cert.two' if t[1]==2 else 'Cert.three',' '.join(tm2(c) for c in t[2:]))
rl=' ++ '.join([])
rulesrc='\n'.join('  | \'%s\' => "%s"'%(s,r) for s,r in rules)
partsrc=[]
proofs=[]
for i,(t,a,b) in enumerate(parts):
    partsrc.append('private def c%d : Cert :=\n  %s'%(i,tm2(t)))
    proofs.append('include hb in\nprivate theorem P%d_ok : Descent P %d %d :=\n  check_sound hp hb c%d %d %d (by decide +kernel)'%(i,a,b,i,a,b))
root=root.replace('P','(P').replace(' ',' ')
import re
root=re.sub(r'\(P(\d+)',r'(P\1_ok hp hb)',root)
hdr=open('hdrT.lean').read().replace('@K@',str(K)).replace('@H@',str(K//9)).replace('@G@',str(G))
src=hdr.replace('@RULES@',rulesrc)+'\n\n'+'\n\n'.join(partsrc)+'\n\nset_option Elab.async false\n\n'+'\n\n'.join(proofs)+'\n\ninclude hb in\nprivate theorem root_sound : Descent P 1 3 :=\n  '+root+'\n\n'+open('tailT.lean').read().replace('@G@',str(G))
open(sys.argv[2],'w').write(src)
print(len(rules),'rules', sum(map(len,enc)),'enc chars', len(parts),'parts', len(src),'bytes')
