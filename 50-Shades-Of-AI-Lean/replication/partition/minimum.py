"""Exact minimum partitions for small uniform alphabets and finite populations.

Run on JSON, or import minimum(D, delta, m, eta) or threshold(D, delta, m, epsilon).
All matrix entries and tolerances must be integers, rational strings or Fractions.
Search enumerates set partitions, with no polynomial running-time claim.
"""
import json,sys
from fractions import Fraction as F
from envelope import envelope, quotient, _rational

def _groups(labels):
    groups={}
    for i,l in enumerate(labels):
        groups.setdefault(l,[]).append(i)
    return list(groups.values())

def _minimum_blocks(E,t):
    """Enumerate unordered partitions in restricted-growth order. Equal
    rows can be kept together because they have the same compatibility."""
    groups=_groups([tuple(r) for r in E])
    n=len(groups)
    d=[[E[a[0]][b[0]] for b in groups] for a in groups]
    best=[[i] for i in range(n)]
    def visit(i,cells):
        nonlocal best
        if len(cells)>=len(best):return
        if i==n:
            best=[a[:] for a in cells]
            return
        for block in cells:
            if all(d[i][j]<=t for j in block):
                block.append(i)
                visit(i+1,cells)
                block.pop()
        cells.append([i])
        visit(i+1,cells)
        cells.pop()
    visit(0,[])
    return [sorted(x for i in a for x in groups[i]) for a in best]

def _answer(cells,metric):
    # Hausdorff metric on the blocks, obtained via the distance-to-block vectors.
    n=len(metric)
    rows=[[min(metric[x][s] for s in block) for x in range(n)] for block in cells]
    code=[[max(abs(u-v) for u,v in zip(a,b)) for b in rows] for a in rows]
    assignment=[None]*n
    for i,block in enumerate(cells):
        for j in block:assignment[j]=i
    lifted=[[code[i][j] for j in assignment] for i in assignment]
    return dict(k=len(cells),blocks=cells,assignment=assignment,code=code,lifted=lifted)

def minimum(D,delta,m,eta=0):
    """Preserve the complete m+1-level grid profile within eta.
    The error check uses the proved isometry via the two envelopes."""
    eta=_rational(eta)
    if eta<0 or m<1:raise ValueError("need eta >= 0 and m >= 1")
    E=envelope(D,delta,m)
    if not eta:
        cells=_groups([tuple(r) for r in E])
    elif m==1:
        cells=_groups([tuple(j for j,v in enumerate(row) if v<=2*eta) for row in E])
    elif 2*eta>=m*_rational(delta):
        cells=[list(range(len(E)))]
    else:
        cells=_minimum_blocks(E,2*eta)
    out=_answer(cells,E)
    W=envelope(out['lifted'],delta,m)
    gap=max(abs(a-b) for r,s in zip(E,W) for a,b in zip(r,s))/2
    # This code attains the optimal gap for its fixed partition.
    diam=max(E[i][j] for c in cells for i in c for j in c)
    assert gap==diam/2 and gap<=eta
    return dict(**out,profile_gap=gap,envelope=E)

def threshold(D,delta,m,epsilon=0):
    """Preserve the pass set at epsilon. Requires 0 <= 2 epsilon < delta."""
    if m<1:raise ValueError("need m >= 1")
    M=quotient(D,delta,m,epsilon)
    out=_answer(_groups([tuple(r) for r in M]),M)
    assert out['lifted']==M and quotient(M,delta,m,epsilon)==M
    return out

def solve(data):
    args=(data['D'],data['delta'],data['m'])
    if 'epsilon' in data:
        if 'eta' in data:raise ValueError("choose epsilon OR eta")
        return threshold(*args,data['epsilon'])
    return minimum(*args,data.get('eta',0))

if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit('Usage: python minimum.py example.json')
    with open(sys.argv[1]) as fp:
        print(json.dumps(solve(json.load(fp)),default=str,indent=2))
