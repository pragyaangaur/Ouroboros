K=16
def nxt(m,a,b):
    return {'A':(a//2,(b+1)//2),'a':(2*a,2*b-1),'B':(3*a//2,3*b//2),'b':(2*a//3,2*b//3),'J':(3*a,3*b),'j':(a//3,b//3),'p':(a//2,b//2)}[m]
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
        u=(x[0]//K,x[1]//K); return u[1]>0 and aligns(K,u,0,1,x) and aligns(K//2,u,0,1,y)
def replay(x,w):
    for m in w:
        y=nxt(m,*x)
        if not permitted(m,x,y): return None
        x=y
    return x
