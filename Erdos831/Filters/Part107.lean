module

public import Erdos831.Filters.Data
public import Erdos831.FourCoverage.Part107

@[expose] public section
namespace Erdos831.RankedPlane.Filters
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
theorem allowed428 : Allowed [0,0,1,1,0,2,1,3,1,3] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,1,0,2,1,3,1,3] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,1,0,2,1,3,1,3] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem allowed429 : Allowed [0,0,1,1,0,2,1,3,2,0] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,1,0,2,1,3,2,0] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,1,0,2,1,3,2,0] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem allowed430 : Allowed [0,0,1,1,0,2,1,3,2,3] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,1,0,2,1,3,2,3] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,1,0,2,1,3,2,3] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem allowed431 : Allowed [0,0,1,1,0,2,1,3,3,0] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,1,0,2,1,3,3,0] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,1,0,2,1,3,3,0] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem part107 (r : List Nat) (hr : r ∈ Coverage.rows107) : r.length=10 ∧ Allowed r := by
  simp only [Coverage.rows107,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨rfl,allowed428⟩
  · exact ⟨rfl,allowed429⟩
  · exact ⟨rfl,allowed430⟩
  · exact ⟨rfl,allowed431⟩
end Erdos831.RankedPlane.Filters
