"""Exact checks of the sharp n-state examples, using integer lengths in 1/N units.

For the full tolerance profile the relevant breakpoints have 2*N*epsilon integral.
The comparison below checks all of them for each tested N,m. Small cases also
enumerate every possible task independently, without shortest paths.
"""
from itertools import product, combinations
from pathlib import Path
import csv

def distances(N,m):
    points=[*range(N),N*m]
    D=[[abs(x-y) for y in points] for x in points]
    Dp=[[min(d,(m-1)*N+1) for d in row] for row in D]
    return D,Dp

def threshold(D,N,m,t):
    mat=[[min(m,(d+t)//N) for d in row] for row in D]
    X=range(N+1)
    for i in X: mat[i][i]=0
    for k in X:
        for i in X:
            for j in X:
                mat[i][j]=min(mat[i][j],mat[i][k]+mat[k][j])
    return mat

def doubled_error_units(D,b,N):
    return max([0]+[N*abs(b[i]-b[j])-D[i][j]
                    for i,j in combinations(range(N+1),2)])

def main():
    rows=[]
    for N,m in product(range(1,11),range(1,7)):
        D,Dp=distances(N,m)
        gap=max(a-c for row,rowp in zip(D,Dp) for a,c in zip(row,rowp))
        if gap!=N-1: raise ValueError(('gap',N,m,gap))
        for t in range(m*N+1):
            if threshold(D,N,m,t)!=threshold(Dp,N,m,t):
                raise ValueError(('profile',N,m,t))
        count=0
        if (m+1)**(N+1)<=10000:
            for b in product(range(m+1),repeat=N+1):
                if doubled_error_units(D,b,N)!=doubled_error_units(Dp,b,N):
                    raise ValueError(('task',N,m,b))
                count+=1
        rows.append([N+1,m,N-1,N,m*N+1,count])
    with open('resolution.csv','w',encoding='utf-8',newline='') as f:
        writer=csv.writer(f)
        writer.writerow(['states','intervals','gap_numerator','gap_denominator',
                         'thresholds_checked','tasks_checked'])
        writer.writerows(rows)
    print(len(rows),'examples,',sum(r[-2] for r in rows),'thresholds,',
           sum(r[-1] for r in rows),'tasks. All checks passed.')
if __name__=='__main__': main()
