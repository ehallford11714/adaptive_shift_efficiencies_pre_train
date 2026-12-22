"""Exhaustive four-state comparison. Standard library only.

p, q : {0,1,2,3} -> {0,1,2,3}. Ternary tasks use {0,3/2,3}.
The decoder is 1-Lipschitz in the
ordinary distance. Doubled errors, distances, and tests use integers.
Run with python enumerate_profiles.py in a writable directory.
"""
from itertools import combinations, product
from collections import Counter
from pathlib import Path
import csv, json
from math import prod

X=tuple(range(4))
pairs=tuple(combinations(X,2))
readings=tuple(product(X,repeat=4))
binary=tuple(product((0,3),repeat=4))
def signature(q):
    return tuple(abs(q[i]-q[j]) for i,j in pairs)
def distances(p):
    return tuple(tuple(abs(a-b) for b in p) for a in p)

def link(p):
    # Minimax path lengths by Floyd-Warshall, independent of the cut tests.
    a=[list(row) for row in distances(p)]
    for k,i,j in product(X,repeat=3):
        a[i][j]=min(a[i][j],max(a[i][k],a[k][j]))
    return tuple(a[i][j] for i,j in pairs)

def feasible(d,q,e):
    # Doubled intervals [2q_i-e, 2q_i+e]. Propagate the lower bounds
    # from all source states, then check the remaining upper constraints.
    fitted=tuple(max(2*q[i]-e-2*d[i][j] for i in X) for j in X)
    return all(abs(2*q[i]-fitted[i])<=e for i in X) and all(
        abs(fitted[i]-fitted[j])<=2*d[i][j] for i,j in pairs)

def compute(p):
    d=distances(p)
    m=signature(p)
    out=[]
    for q in readings:
        # No intermediate tick is needed since the formula gives integer 2e.
        val=next(i for i in range(4) if feasible(d,q,i))
        expected=max([0]+[a-b for a,b in zip(signature(q),m)])
        if val!=expected: raise ValueError((p,q,val,expected))
        out.append(val)
    return tuple(out)

def ternary(p):
    # Double the spatial and task coordinates once more. The entries of
    # the resulting profile are 4 times the unscaled errors.
    d=distances(tuple(2*x for x in p))
    result=[]
    for q in product((0,3,6),repeat=4):
        e=next(i for i in range(7) if feasible(d,q,i))
        result.append(e)
    return tuple(result)

def check_paths(p):
    # b counts the number of intervals, with step 3/b.
    # h = 2*b*epsilon is integral at every breakpoint.
    d=distances(p)
    for b in (1,2,3):
        sig=[signature(q) for q in product(range(b+1),repeat=4)]
        for h in range(3*b+1):
            mat=[[min(b,(b*x+h)//3) for x in row] for row in d]
            for i in X: mat[i][i]=0
            for k,i,j in product(X,repeat=3):
                mat[i][j]=min(mat[i][j],mat[i][k]+mat[k][j])
            feasible_sigs=[s for s in sig if all(3*a<=b*d[i][j]+h for a,(i,j) in zip(s,pairs))]
            if tuple(max(v) for v in zip(*feasible_sigs))!=tuple(mat[i][j] for i,j in pairs):
                raise ValueError(('threshold path mismatch',p,b,h))

def partition(p):
    labels={}
    return tuple(labels.setdefault(t,len(labels)) for t in p)

def entropy_code(p):
    # With a uniform source, H = ln(4)-ln(code)/4.
    return prod(n**n for n in Counter(p).values())

def encode(vec):
    return ''.join(str(i) for i in vec)

def check_equiv(a,b):
    if len(set(zip(a,b)))!=len(set(a)) or len(set(a))!=len(set(b)):
        raise ValueError('Not equivalent partitions of the set of readings')

def main():
    met=[signature(p) for p in readings]
    ul=[link(p) for p in readings]
    f=[compute(p) for p in readings]
    tri=[ternary(p) for p in readings]
    for p in readings: check_paths(p)
    ids=[readings.index(q) for q in binary]
    b=[tuple(row[i] for i in ids) for row in f]
    parts=[partition(p) for p in readings]
    ent=[entropy_code(p) for p in readings]
    check_equiv(f,met)
    check_equiv(tri,met)
    check_equiv(b,ul)
    check_equiv(parts,[tuple(a==0 for a in m) for m in met])
    for i,j in product(range(len(readings)),repeat=2):
        directed=max(a-z for a,z in zip(f[i],f[j]))
        expected=max([0]+[a-z for a,z in zip(met[j],met[i])])
        if directed!=expected: raise ValueError(('wrong directed comparison',i,j))
    with open('profiles.csv','w',encoding='utf-8',newline='') as file:
        w=csv.writer(file)
        w.writerow(['reading','entropy_code','partition','metric','single_link','binary_twice_error','ternary_four_times_error','four_level_twice_error'])
        for i,p in enumerate(readings):
            w.writerow([encode(p),ent[i],encode(parts[i]),encode(met[i]),encode(ul[i]),encode(b[i]),encode(tri[i]),encode(f[i])])
    data={'readings':len(readings),'task_reading_pairs':len(readings)**2,
          'ordered_profile_comparisons':len(readings)**2,
          'ternary_task_reading_pairs':len(readings)*81,
          'threshold_matrices':len(readings)*(4+7+10),
          'binary_tasks':len(binary),'four_level_tasks':len(readings),
          'classes':{k:len(set(v)) for k,v in [('entropy',ent),('partition',parts),
              ('binary_profile',b),('single_link',ul),('ternary_profile',tri),('four_level_profile',f),('metric',met)]}}
    print(json.dumps(data,indent=2))
    Path('counts.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf-8')
if __name__=='__main__': main()
