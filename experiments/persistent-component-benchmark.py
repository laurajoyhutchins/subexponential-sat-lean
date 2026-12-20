"""Compare reconstruction after every product to persistent reduced buffers.
Uses the same packed codec, transform, cap, depth and exact signed inputs.
This is a synthetic arithmetic experiment, not a machine-resource certificate.
"""
from importlib import import_module
from random import Random
from statistics import median
from time import perf_counter

codec=import_module('mixed-guard-benchmark')


def split(c,s,t,d,xs,sign=1):
    if not s or not d:
        yield s,t,sign,xs
    else:
        total,low=codec.split_axis(c,s,t,xs)
        yield from split(c,s-1,t,d-1,total,sign)
        yield from split(c,s-1,t+1,d-1,low,-sign)


def reconstructed(c,a,d,factors,stats):
    acc=factors[0]
    for f in factors[1:]:
        acc=codec.hybrid(c,a,d,acc,f,stats)
    return sum(acc[-(c+1):])


def persistent(c,a,d,factors,stats):
    acc=list(split(c,a,1,d,factors[0]))
    for f in factors[1:]:
        acc=[(s,t,sign,codec.packed(c,s,t,l,r,stats))
             for (s,t,sign,l),(_,_,_,r) in zip(acc,split(c,a,1,d,f),strict=True)]
    # Remaining saturated axes must all equal c+1. The contiguous suffix
    # contains precisely those coefficients, summed over all retained low axes.
    return sum(sign*sum(xs[-(c+1)**t:]) for s,t,sign,xs in acc)


def run():
    rng=Random(20261220)
    checks=0
    for c in range(3):
        for a in range(4):
            n=(c+1)*(c+2)**a
            if n>100:
                continue
            for density in (0.3,1.0):
                for count in (1,2,4):
                    factors=[[rng.randrange(-3,4) if rng.random()<density else 0
                              for _ in range(n)] for _ in range(count)]
                    expected=factors[0]
                    for f in factors[1:]:
                        expected=codec.direct(c,a,expected,f)
                    expected=sum(expected[-(c+1):])
                    for d in range(a+1):
                        assert reconstructed(c,a,d,factors,[0]*4)==expected
                        assert persistent(c,a,d,factors,[0]*4)==expected
                        checks+=1
    print('independent scalar comparisons per plan:',checks,flush=True)
    print('cap,axes,depth,cells,factors,reconstructed_ms,persistent_ms,speedup',flush=True)
    for c,a,d in [(0,8,4),(1,6,5),(2,5,5),(3,4,4),(4,4,4),(8,3,3)]:
        n=(c+1)*(c+2)**a
        factors=[[rng.randrange(-2,3) for _ in range(n)] for _ in range(6)]
        expected=reconstructed(c,a,d,factors,[0]*4)
        assert persistent(c,a,d,factors,[0]*4)==expected
        times=[[],[]]
        plans=(reconstructed,persistent)
        for trial in range(3):
            for i in (trial%2,1-trial%2):
                t=perf_counter(); got=plans[i](c,a,d,factors,[0]*4)
                times[i].append((perf_counter()-t)*1000)
                assert got==expected
        b,p=map(median,times)
        print(f'{c},{a},{d},{n},{len(factors)},{b:.3f},{p:.3f},{b/p:.3f}',flush=True)


if __name__=='__main__':
    run()
