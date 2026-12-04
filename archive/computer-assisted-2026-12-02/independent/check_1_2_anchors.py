# Independent recomputation (no shared code with verify.cpp): numpy bit-vectors over all 8192 signings.
import itertools, numpy as np, random
N=13
X=np.array(list(itertools.product((1,-1),repeat=N)),dtype=np.int8)       # 8192 x 13
def covered(row):                 # boolean over signings: |row.x| >= 7
    return np.abs(X@np.array(row,dtype=np.int8))>=7
def pairs(mask): return int(mask.sum())//2    # covered sets are antipode-symmetric
one=[1]*N
U1=covered(one); print("capacity full row", pairs(U1))
# A=1: best gain of one more row outside U1, by support size, exhausting rows up to column permutation
def best_gain(U, k):
    g=0
    for neg in range(k+1):
        row=[-1]*neg+[1]*(k-neg)+[0]*(N-k)
        g=max(g, pairs(covered(row)&~U))
    return g
g13=best_gain(U1,13); g11=best_gain(U1,11)
caps={k:pairs(covered([1]*k+[0]*(N-k))) for k in range(N+1)}
print("capacities",caps)
other=max(v for k,v in caps.items() if k not in (11,13))
for f in (6,7): print("A=1 f=%d upper=%d"%(f, pairs(U1)+(f-1)*g13+(13-f)*max(other,g11)), "g13",g13,"g11",g11)
# A=2, f=8: second anchor has j minus signs, j=0..6 (negation symmetry), extra rows: counts of +,-,0 in each block
best=0
for j in range(0,7):
    a2=[-1]*j+[1]*(N-j); U=U1|covered(a2); G={13:0,11:0}
    for p1 in range(j+1):
        for n1 in range(j+1-p1):
            for p2 in range(N-j+1):
                for n2 in range(N-j+1-p2):
                    k=p1+n1+p2+n2
                    if k not in G: continue
                    row=[1]*p1+[-1]*n1+[0]*(j-p1-n1)+[1]*p2+[-1]*n2+[0]*(N-j-p2-n2)
                    G[k]=max(G[k], pairs(covered(row)&~U))
    best=max(best, pairs(U)+6*G[13]+5*max(other,G[11]))
print("A=2 f=8 upper=%d"%best)
# Sanity (not proof): random ternary matrices never cover everything, and best coverage seen
random.seed(1); top=0
for t in range(3000):
    f=random.randint(6,13); M=[[random.choice((1,-1)) for _ in range(N)] for _ in range(f)]
    for _ in range(13-f):
        r=[random.choice((1,-1)) for _ in range(N)]
        for i in random.sample(range(N),2): r[i]=0
        M.append(r)
    c=np.zeros(len(X),bool)
    for r in M: c|=covered(r)
    top=max(top,pairs(c))
print("random matrices: best pairs covered",top,"of 4096")
