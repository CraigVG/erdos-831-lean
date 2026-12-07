"""Generate five-point orbit masks. Lean independently rebuilds each mask
from all vertex and colour permutations and checks all 3^10 words."""
import json
import sys
from itertools import combinations, permutations
from pathlib import Path

words=sorted(json.loads(Path(sys.argv[1]).read_text())["patterns"])
out=Path(sys.argv[2])
ts=list(combinations(range(5),3))
vertex=[[ts.index(tuple(sorted(p[i] for i in t))) for t in ts] for p in permutations(range(5))]
def fmt(w): return "["+",".join(w)+"]"
src=["module","","public import Erdos831.WordCoverage","","@[expose] public section","","namespace Erdos831.Laurent","set_option maxRecDepth 8192",
     "set_option maxHeartbeats 4000000"]
names=[]; total=0
for i,w in enumerate(words):
    mask=0
    for p in vertex:
        for c in permutations(range(3)):
            k=sum(c[int(w[j])]*3**l for l,j in enumerate(p))
            mask |= 1<<k
    assert total & mask == 0
    total |= mask
    name="orbit_"+w
    src.append(f"def {name} : List Nat := {fmt(w)}")
    src.append(f"private theorem mask{i} : bits (orbit {name}) = {hex(mask)} := by decide +kernel")
    names.append(name)
src.extend(["def representatives : List (List Nat) := ["+",".join(names)+"]",
    "def fullMask : Nat := "+hex(total),
    "private theorem fullMask_eq : combined representatives = fullMask := by",
    "  simp only [representatives,combined,"+",".join("mask"+str(i) for i in range(len(names)))+"]",
    "  rfl",
    "private def block (b : Nat) := (List.range 243).all fun j =>",
    "  let k := 243*b+j",
    "  !legal (unpack k) || fullMask.testBit k"])
for i in range(243):
    src.append(f"private theorem block{i} : block {i} = true := by decide +kernel")
src.extend(["private theorem allBlocks (b : Fin 243) : block b = true := by", "  fin_cases b"])
src.extend(f"  · exact block{i}" for i in range(243))
src.extend(["theorem orbit_coverage (w : Fin 10 → Fin 3) (hw : legal (List.ofFn fun i => (w i).val)) :",
    "    ∃ r ∈ representatives, (finFunctionFinEquiv w).val ∈ orbit r := by",
    "  let k := (finFunctionFinEquiv w).val",
    "  have hlt : k < 59049 := (finFunctionFinEquiv w).isLt",
    "  have h := allBlocks ⟨k/243,by omega⟩",
    "  have hj := (List.all_eq_true.mp h) (k%243) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))",
    "  change (!legal (unpack (243*(k/243)+k%243)) || fullMask.testBit (243*(k/243)+k%243)) = true at hj",
    "  rw [Nat.div_add_mod] at hj; unfold k at hj; rw [unpack_code] at hj",
    "  apply combined_mem.mp", "  rw [fullMask_eq]", "  rw [show legal _ = true from hw] at hj; exact hj",
    "#print axioms orbit_coverage","end Erdos831.Laurent"])
out.write_text("\n".join(src)+"\n")
print(len(words),total.bit_count(),out.stat().st_size,flush=True)
