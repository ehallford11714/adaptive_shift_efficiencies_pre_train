"""Recompute all reported analysis files from archived model output without network access."""
import sys,subprocess,tempfile,shutil,os
from pathlib import Path
base=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as t:
    q=Path(t)/'results'
    shutil.copytree(base/'results',q)
    def execute(script,*args):
        subprocess.run([sys.executable,str(base/script),*map(str,args)],cwd=base,check=True)
    derived=[]
    for f in list(q.iterdir()):
        if f.suffix=='.csv' or f.name.endswith('_analysis.json'):
            derived.append(f.name)
            f.unlink()
    execute('analyze.py',q)
    execute('follow_analysis.py',q)
    expected=base/'results'
    bad=[name for name in derived if not (q/name).exists() or (q/name).read_bytes()!=(expected/name).read_bytes()]
    print(len(derived),'derived files;',len(bad),'byte differences',bad)
    lean=Path(t)/'WorkData.lean'
    execute('witness.py',lean)
    assert lean.read_bytes()==(base.parents[1]/'WorkData.lean').read_bytes()
    print('Integer distance evidence and Lean input file reproduced exactly.')
    if bad:raise SystemExit('Review differences. BLAS, platform and library versions can affect last digits.')
