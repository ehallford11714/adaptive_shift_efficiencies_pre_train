import WorkWitness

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

def qwen : Shape := ⟨24, 896, 128, 4864, 151936⟩

def qwenRows : Fin 8 → Row
  | 0 => ⟨21157110619762253649945, 272475726594578708503765, 44166316332827969411456, 75926274034497422574986, 914⟩ -- item 54
  | 1 => ⟨68395639674708469166469, 1456643019074829113184889, 115189858703221790086656, 315639083554811867556764, 1126⟩ -- item 106
  | 2 => ⟨1402662456911230110011018, 284590238313380660505313, 392751251808988673249792, 631810131990298972519131, 869⟩ -- item 101
  | 3 => ⟨72371626446255635659513, 380103773679406001090305, 87178964282015620125216, 165857554303498838710821, 974⟩ -- item 121
  | 4 => ⟨5099003538104650311064089, 77915302781598729991869, 388821107334109749718656, 630309768729524789520148, 875⟩ -- item 78
  | 5 => ⟨361549889967603031737960433, 115870862408018388291713, 28663036495177222785824, 6472487740743146340232861, 1411⟩ -- item 48
  | 6 => ⟨115870862408018388291713, 316237801572724197654422, 23673430561766872325248, 191422952631724251609123, 1323⟩ -- item 48
  | _ => ⟨95963540806039224333990, 460037359648584643811609, -11840054932189163150528, 210111432185256152343208, 1414⟩ -- item 159

theorem qwen_valid (i : Fin 8) : Valid (qwenRows i) := by
  fin_cases i <;> decide

theorem qwen_sum : (∑ i, (qwenRows i).t) = 8906 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  rfl

theorem qwen_length {X A : Type*} [Fintype X] [Nonempty X] [PseudoMetricSpace A]
    (p : ℕ → X → A)
    (h : ∀ i : Fin 8, ∃ s x, Represents (qwenRows i) s (dist (p i x) (p (i.val+1) x))) :
    8 < Path.total Path.movement p 8 := by
  have hl := path_lower qwenRows p qwen_valid h
  rw [qwen_sum] at hl
  exact lt_of_lt_of_le (by norm_num) hl

theorem qwen_counts :
    macs qwen 64 5 = 2484213760 ∧ macs qwen 64 8 = 3975258112 ∧
    kvReads qwen 64 8 = 3366912 ∧ kvWrites qwen 8 = 49152 ∧
    withCue qwen 64 8 = 5194420224 ∧ checked qwen 64 8 = 14943072256 := by
  rw [checked_split, overhead_closed, with_cue_closed, cue_sub,
    kv_reads_closed, kv_writes_closed, macs_closed, macs_closed, macs_closed, macs_closed]
  decide

def smol : Shape := ⟨30, 576, 192, 1536, 49152⟩

def smolRows : Fin 8 → Row
  | 0 => ⟨38199493197867923674725, 679140620416781181071, 2911250728345970961152, 5093410204372570879404, 925⟩ -- item 17
  | 1 => ⟨679140620416781181071, 8759414123466431935977, 1164021713636073761408, 2439031353283206176762, 1022⟩ -- item 17
  | 2 => ⟨8759414123466431935977, 12290780248694298485102, 5384631754910731090688, 10375935336095493559176, 980⟩ -- item 17
  | 3 => ⟨12290780248694298485102, 587660814738807821635, 922317976869159492888, 2687528592354570367770, 1146⟩ -- item 17
  | 4 => ⟨587660814738807821635, 161619577601076548869, 173640234907290577610, 308184186243860702161, 934⟩ -- item 17
  | 5 => ⟨161619577601076548869, 140793134095412609053417, 1322667654938035666592, 4770212454559263617432, 1202⟩ -- item 17
  | 6 => ⟨2682734982294864597178, 2407271282871318269425, 1084525003638038601960, 2541273476513836753770, 1070⟩ -- item 75
  | _ => ⟨167560904270316989436093, 39901935221438813180021, 12393718406433918031232, 81767990973484842731196, 1302⟩ -- item 144

theorem smol_valid (i : Fin 8) : Valid (smolRows i) := by
  fin_cases i <;> decide

theorem smol_sum : (∑ i, (smolRows i).t) = 8581 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  rfl

theorem smol_length {X A : Type*} [Fintype X] [Nonempty X] [PseudoMetricSpace A]
    (p : ℕ → X → A)
    (h : ∀ i : Fin 8, ∃ s x, Represents (smolRows i) s (dist (p i x) (p (i.val+1) x))) :
    8 < Path.total Path.movement p 8 := by
  have hl := path_lower smolRows p smol_valid h
  rw [smol_sum] at hl
  exact lt_of_lt_of_le (by norm_num) hl

theorem smol_counts :
    macs smol 64 5 = 683976960 ∧ macs smol 64 8 = 1094777856 ∧
    kvReads smol 64 8 = 6312960 ∧ kvWrites smol 8 = 92160 ∧
    withCue smol 64 8 = 1449266688 ∧ checked smol 64 8 = 4281444864 := by
  rw [checked_split, overhead_closed, with_cue_closed, cue_sub,
    kv_reads_closed, kv_writes_closed, macs_closed, macs_closed, macs_closed, macs_closed]
  decide

end ShadeInfo.Measured
