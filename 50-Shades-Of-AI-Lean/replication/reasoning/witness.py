"""Extract exact integer witnesses from the saved float32 paths and rebuild WorkData.lean."""
from pathlib import Path
import math,json,sys
import numpy as np
base=Path(__file__).resolve().parent
out=Path(sys.argv[1]) if len(sys.argv)>1 else base.parents[1]/'WorkData.lean'
p=base/'results'
def clear(v):
    parts=[float(x).as_integer_ratio() for x in v]
    scale=max(d for _,d in parts)
    return [n*(scale//d) for n,d in parts]
def extract(name):
    raw=np.load(p/(name+'_follow.npz'))['path']
    h=raw.astype('d');h=h/np.linalg.norm(h,axis=-1,keepdims=True)
    u=[]
    for i in range(8):
        dist=np.linalg.norm(h[:,i+1]-h[:,i],axis=1)
        x=int(dist.argmax())
        v,w=map(clear,(raw[x,i],raw[x,i+1]))
        a=sum(j*j for j in v); b=sum(j*j for j in w)
        c=sum(j*k for j,k in zip(v,w));r=math.isqrt(a*b)
        t=min(1414,int(dist[x]*1000))
        while 2000000*c>(2000000-t*t)*r:t-=1
        assert r>0 and r*r<=a*b and t>=0 and t*t<=2000000
        u.append((a,b,c,r,t,x))
    return u
src="""import WorkWitness

/-!
# Finite checks from the two decoder runs

The model shapes and integers come from the archived observations. The
statements certify exact arithmetic for these inputs. The correspondence
between the stored tensors and the inputs is audited by witness.py.
-/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace ShadeInfo.Measured
open Witness Decode DecodeBall WorkPolicy

"""
for name in ['qwen','smol']:
    u=extract(name); tt=sum(x[4] for x in u)
    assert tt>8000
    s=json.loads((p/(name+'_model.json')).read_text())['shape']
    L,d,v,m,V=[s[k] for k in ('L','d','v','m','V')]
    C=lambda n,k:k*(L*(2*d*d+2*d*v+3*d*m)+d*V)+L*d*k*(2*n+k+1)
    W=C(64,11)-2*d*V
    P=C(64,8)+sum(C(64+k,3)-2*d*V for k in range(9))
    src+=f'def {name} : Shape := ⟨{L}, {d}, {v}, {m}, {V}⟩\n\n'
    src+=f'def {name}Rows : Fin 8 → Row\n'
    for i,(a,b,c,r,t,x) in enumerate(u):
        src+=f'  | {i if i!=7 else "_"} => ⟨{a}, {b}, {c}, {r}, {t}⟩ -- item {x}\n'
    src+=f"""
theorem {name}_valid (i : Fin 8) : Valid ({name}Rows i) := by
  fin_cases i <;> decide

theorem {name}_sum : (∑ i, ({name}Rows i).t) = {tt} := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  rfl

theorem {name}_length {{X A : Type*}} [Fintype X] [Nonempty X] [PseudoMetricSpace A]
    (p : ℕ → X → A)
    (h : ∀ i : Fin 8, ∃ s x, Represents ({name}Rows i) s (dist (p i x) (p (i.val+1) x))) :
    8 < Path.total Path.movement p 8 := by
  have hl := path_lower {name}Rows p {name}_valid h
  rw [{name}_sum] at hl
  exact lt_of_lt_of_le (by norm_num) hl

theorem {name}_counts :
    macs {name} 64 5 = {C(64,5)} ∧ macs {name} 64 8 = {C(64,8)} ∧
    kvReads {name} 64 8 = {L*v*8*137} ∧ kvWrites {name} 8 = {2*L*v*8} ∧
    withCue {name} 64 8 = {W} ∧ checked {name} 64 8 = {P} := by
  rw [checked_split, overhead_closed, with_cue_closed, cue_sub,
    kv_reads_closed, kv_writes_closed, macs_closed, macs_closed, macs_closed, macs_closed]
  decide

"""
    print(name,tt,C(64,5),C(64,8),W,P)
src+='end ShadeInfo.Measured\n'
out.write_text(src)
