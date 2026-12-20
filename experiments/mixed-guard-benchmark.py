"""Exact integer ownership convolution: experiment, not a machine certificate."""
from functools import lru_cache
from itertools import product
from math import prod
from random import Random
from statistics import median
from time import perf_counter
import argparse

@lru_cache(maxsize=64)
def layout(c, s, t):
    # All saturated axes first; final truncated axis is most significant
    # in guard rank, so its high coefficients need not be decoded.
    dims=(c+2,)*s+(c+1,)*t
    guards=(2*c+3,)*s+(2*c+1,)*(t-1)+(c+1,)
    stride=[prod(guards[:i]) for i in range(len(guards))]
    keys=list(product(*(range(d) for d in dims)))
    ranks=[sum(x*w for x,w in zip(k,stride)) for k in keys]
    n=prod(guards)
    targets=[]
    for i in range(n):
        j=i; out=0
        for axis,(g,d) in enumerate(zip(guards,dims)):
            j,k=divmod(j,g)
            if axis<s: k=min(k,c+1)
            elif k>c: out=-1; break
            out=out*d+k
        targets.append(out)
    return ranks,targets

def pack(xs,ranks,n,width):
    p=bytearray(n*width); m=bytearray(n*width)
    for x,i in zip(xs,ranks):
        if x:
            b=i*width
            (p if x>0 else m)[b:b+width]=abs(x).to_bytes(width,'little')
    return int.from_bytes(p,'little')-int.from_bytes(m,'little')

def packed(c,s,t,left,right,stats):
    ranks,targets=layout(c,s,t)
    if not any(left) or not any(right): return [0]*len(left)
    # Each raw convolution coefficient sees at most one partner per input
    # rank (before saturation). Use L1*Linf instead of L1*L1.
    lm=sum(map(abs,left)); rm=sum(map(abs,right))
    bound=min(lm*max(map(abs,right)),rm*max(map(abs,left)))
    width=max(1,(bound.bit_length()+8)//8)
    n=len(targets); bits=8*width; half=1<<(bits-1)
    x=pack(left,ranks,n,width); y=pack(right,ranks,n,width)
    z=x*y
    stats[0]+=n; stats[1]=max(stats[1],n); stats[2]=max(stats[2],x.bit_length(),y.bit_length(),z.bit_length()); stats[3]+=1
    bias=int.from_bytes(half.to_bytes(width,'little')*n,'little')
    raw=((z+bias) & ((1<<(bits*n))-1)).to_bytes(n*width,'little')
    out=[0]*len(left)
    for i,k in enumerate(targets):
        if k>=0:
            j=i*width
            out[k]+=int.from_bytes(raw[j:j+width],'little')-half
    return out

def split_axis(c,s,t,xs):
    """One transform, shared by reconstructed and persistent products."""
    stride=(c+2)**(s-1)*(c+1)**t
    blocks=[xs[k*stride:(k+1)*stride] for k in range(c+2)]
    q=(c+1)**t; n=(c+2)**(s-1)
    total=list(map(sum,zip(*blocks)))
    low=[v for i in range(n) for k in range(c+1) for v in blocks[k][i*q:(i+1)*q]]
    return total,low

def restore_axis(c,s,t,total,low):
    q=(c+1)**t; n=(c+2)**(s-1)
    parts=[[v for i in range(n) for v in low[(i*(c+1)+k)*q:(i*(c+1)+k+1)*q]] for k in range(c+1)]
    high=[v-sum(z) for v,z in zip(total,zip(*parts))]
    return sum(parts,[])+high

def hybrid(c,a,depth,left,right,stats):
    def go(s,t,d,l,r):
        if not s or not d: return packed(c,s,t,l,r,stats)
        lt,ll=split_axis(c,s,t,l); rt,rl=split_axis(c,s,t,r)
        total=go(s-1,t,d-1,lt,rt)
        low=go(s-1,t+1,d-1,ll,rl)
        return restore_axis(c,s,t,total,low)
    return go(a,1,depth,left,right)

def direct(c,a,left,right):
    keys=list(product(*([range(c+2)]*a+[range(c+1)])))
    out=dict.fromkeys(keys,0)
    for i,x in zip(keys,left):
        if x:
            for j,y in zip(keys,right):
                if y and i[-1]+j[-1]<=c:
                    k=tuple(min(c+1,u+v) for u,v in zip(i[:-1],j[:-1]))+(i[-1]+j[-1],)
                    out[k]+=x*y
    return list(out.values())

def run(cold=False):
    rng=Random(20261219); count=0
    for c in range(4):
        for a in range(4):
            n=(c+1)*(c+2)**a
            if n>160: continue
            for density in (0.2,1.0):
                for _ in range(4):
                    l=[rng.randrange(-9,10) if rng.random()<density else 0 for _ in range(n)]
                    r=[rng.randrange(-9,10) if rng.random()<density else 0 for _ in range(n)]
                    expected=direct(c,a,l,r)
                    for d in range(a+1):
                        assert hybrid(c,a,d,l,r,[0]*4)==expected,(c,a,d)
                        count+=1
    print('direct coefficientwise comparisons',count,flush=True)
    print("layout_cache=" + ("cold" if cold else "warm"), flush=True)
    print('cap,axes,cells,depth,median_ms,total_guard,peak_guard,peak_integer_bits,products',flush=True)
    for c,a in [(0,8),(1,6),(2,5),(3,4),(4,4),(8,3)]:
        n=(c+1)*(c+2)**a
        l=[rng.randrange(-8,9) for _ in range(n)];r=[rng.randrange(-8,9) for _ in range(n)]
        expected=hybrid(c,a,0,l,r,[0]*4)
        for d in range(a+1):
            times=[]
            for trial in range(4):
                if cold: layout.cache_clear()
                stats=[0]*4; start=perf_counter(); got=hybrid(c,a,d,l,r,stats); elapsed=perf_counter()-start
                assert got==expected,(c,a,d)
                if trial:times.append(elapsed*1000)
            print(f'{c},{a},{n},{d},{median(times):.3f},'+','.join(map(str,stats)),flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cold',action='store_true',help='include fresh rank and routing layout construction')
    run(parser.parse_args().cold)
