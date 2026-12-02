# Independent check of the 3-anchor cases (f=9, f=10). No symmetry reduction on the block counts beyond ordering
# of columns: every composition of 13 into 4 blocks is tried (a superset of the verifier's 154 classes).
import itertools, numpy as np
N=13
X=np.array(list(itertools.product((1,-1),repeat=N)),dtype=np.int16)
def cov(row): return np.abs(X@np.array(row,dtype=np.int16))>=7
best={9:0,10:0}; classes=0
for c in itertools.product(range(N+1),repeat=3):
    if sum(c)>N: continue
    blocks=list(c)+[N-sum(c)]                      # labels 00,01,10,11 for anchors 2,3
    a1=[1]*N; a2=[]; a3=[]
    for lab,n in enumerate(blocks):
        a2+=[-1 if lab&1 else 1]*n; a3+=[-1 if lab&2 else 1]*n
    U=cov(a1)|cov(a2)|cov(a3); nU=int(U.sum())//2; notU=~U
    G={11:0,13:0}
    opts=[[(p,m) for p in range(n+1) for m in range(n+1-p)] for n in blocks]
    for ch in itertools.product(*opts):
        k=sum(p+m for p,m in ch)
        if k not in G: continue
        row=[]
        for (p,m),n in zip(ch,blocks): row+=[1]*p+[-1]*m+[0]*(n-p-m)
        g=int((cov(row)&notU).sum())//2
        if g>G[k]: G[k]=g
    classes+=1
    for f in (9,10): best[f]=max(best[f], nU+(f-3)*G[13]+(13-f)*max(160,G[11]))
print("3 anchors,",classes,"block counts (all compositions): f=9 upper=%d f=10 upper=%d"%(best[9],best[10]))
