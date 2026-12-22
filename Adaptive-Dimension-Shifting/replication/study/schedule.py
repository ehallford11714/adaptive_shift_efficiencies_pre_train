"""Schedule the non-dense runs. Use from the project directory."""
from train import SEEDS, runs, tag
def jobs():
    groups=[[] for _ in range(5)]
    times=[0]*len(groups)
    for args in sorted((a for s in SEEDS for a in runs(s) if a[2]!='dense'),key=lambda a:-a[1]):
        _,w,m,k=args
        j=times.index(min(times));groups[j].append(args)
        times[j]+=10+.0017*w*w+(4 if k==1 else 0)
    # Begin with paired narrow trials before moving to wider models.
    return [sorted(g,key=lambda u:(0 if u[1]==16 and u[3] in (0,100) else 1,-u[1])) for g in groups]
if __name__=='__main__':
    for j,g in enumerate(jobs()):print(' '.join(tag(*u) for u in g))

