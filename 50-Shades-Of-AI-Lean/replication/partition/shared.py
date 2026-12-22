"""One alphabet assignment over several geometries, with a new metric per time."""
from envelope import envelope, _rational
from minimum import _answer, _minimum_blocks, _groups

def shared(trajectory, delta, m, eta):
    eta=_rational(eta)
    if m<1 or eta<0:raise ValueError("need m >= 1, eta >= 0")
    E=[envelope(D,delta,m) for D in trajectory]
    if not E or len(set(map(len,E)))!=1:
        raise ValueError("supply nonempty aligned snapshots of the same population")
    n=len(E[0])
    W=[[max(A[i][j] for A in E) for j in range(n)] for i in range(n)]
    if m==1:
        cells=_groups([tuple(j for j,v in enumerate(row) if v<=2*eta) for row in W])
    elif not eta:
        cells=_groups([tuple(row) for row in W])
    elif 2*eta>=_rational(delta)*m:
        cells=[list(range(n))]
    else:
        cells=_minimum_blocks(W,2*eta)
    answers=[]
    for A in E:
        ans=_answer(cells,A)
        C=envelope(ans['lifted'],delta,m)
        gap=max(abs(a-b) for row,col in zip(A,C) for a,b in zip(row,col))/2
        assert gap<=eta and gap==max(A[i][j] for block in cells for i in block for j in block)/2
        answers.append(dict(**ans,profile_gap=gap))
    return dict(k=len(cells),blocks=cells,geometry=answers,worst=W)

if __name__=='__main__':
    from minimum import minimum
    from fractions import Fraction as F
    from itertools import product
    from test_minimum import brute_k
    def line(x):return [[abs(a-b) for a in x] for b in x]
    trace=[line(x) for x in [(0,0,1),(0,1,0)]]
    assert all(minimum(D,1,1)['k']==2 for D in trace)
    assert shared(trace,1,1,0)['k']==3
    data=[line(x) for x in product(range(2),repeat=3)]
    trials=0
    for a,b in product(data,repeat=2):
        for m in (1,2):
            for eta in [F(0),F(1,4),F(1,2)]:
                r=shared([a,b],F(1,m),m,eta)
                assert r['k']==brute_k(r['worst'],2*eta)
                trials+=1
    print('Two charts of size 2 need a shared alphabet of size 3.')
    print(trials,'joint optima passed')
