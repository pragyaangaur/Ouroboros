# Exact semantics of DeepTowerBinaryBudget moves, with the binary jump at level G (x = 2^(G+1) u  <-  y = 2^G u).
import sys, heapq, json
G=int(sys.argv[1]); POPS=int(sys.argv[2]); MAXM=int(sys.argv[3]); MOD=int(sys.argv[4]); RES=int(sys.argv[5])
K=3**(G+2)
def nxt(m,a,b):
    if m=='A': return (a//2,(b+1)//2)
    if m=='a': return (2*a,2*b-1)
    if m=='B': return (3*a//2,3*b//2)
    if m=='b': return (2*a//3,2*b//3)
    if m=='J': return (3*a,3*b)
    if m=='j': return (a//3,b//3)
    if m=='p': return (a//9,b//9)
def aligns(L,x,s,R,y): return L*x[0]==R*y[0] and L*x[1]+s==R*y[1]
def residue(p,m,r): return p[0]%m==0 and p[1]%m==r
def permitted(m,x,y):
    if m=='A': return aligns(1,x,1,2,y)
    if m=='a': return aligns(1,y,1,2,x)
    if m=='B': return x[1]>0 and aligns(3,x,0,2,y)
    if m=='b': return y[1]>0 and aligns(3,y,0,2,x)
    if m=='J': return residue(x,4,3) and aligns(3,x,0,1,y)
    if m=='j': return residue(y,4,3) and aligns(3,y,0,1,x)
    if m=='p':
        u=(x[0]//K,x[1]//K)
        return u[1]>0 and u[0]%MOD==0 and u[1]%MOD==RES and aligns(K,u,0,1,x) and aligns(K//9,u,0,1,y)
def leafok(x,y): return 0<x[1] and 2<=y[1] and y[0]<=x[0] and y[1]<x[1]
def solve(a0,b0):
    s=(a0,b0); seen={s:None}; q=[(a0,0,s)]; pops=0
    while q and pops<POPS:
        _,d,x=heapq.heappop(q); pops+=1
        if x!=s and leafok(s,x):
            w=[];z=x
            while seen[z]: z,m=seen[z]; w.append(m)
            return ''.join(w[::-1])
        for m in 'AaBbJjp':
            y=nxt(m,*x)
            if y[0]<=0 or y[1]<0 or y[0]>64*a0*2**40: continue
            if not permitted(m,x,y): continue
            if y not in seen: seen[y]=(x,m); heapq.heappush(q,(y[0]+d,d+1,y))
    return None
def fac(M):
    v2=(M&-M).bit_length()-1; m=M>>v2; v3=0
    while m%3==0: m//=3; v3+=1
    return 3 if v3<G+2 else 2
fails=[]; nleaf=[0]
def build(a,b):
    w=solve(a,b)
    if w is not None: nleaf[0]+=1; return ['L',w]
    if a>=MAXM: fails.append((a,b)); return ['F']
    f=fac(a)
    return ['S',f]+[build(f*a,b+i*a) for i in range(f)]
tree=build(1,3)
print('G',G,'mod',MOD,'res',RES,'leaves',nleaf[0],'fails',fails[:10],flush=True)
json.dump(tree,open('tm_%d_%d_%d.json'%(G,MOD,RES),'w'))
