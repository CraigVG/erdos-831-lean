module

public import Erdos831.Filters.Data
public import Erdos831.FourCoverage.Part104

@[expose] public section
namespace Erdos831.RankedPlane.Filters
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
theorem allowed416 : Allowed [0,0,1,1,0,2,1,1,2,3] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,1,0,2,1,1,2,3] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,1,0,2,1,1,2,3] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem allowed417 : Allowed [0,0,1,1,0,2,1,1,3,3] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,1,0,2,1,1,3,3] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,1,0,2,1,1,3,3] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem allowed418 : Allowed [0,0,1,1,0,2,1,2,0,3] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,1,0,2,1,2,0,3] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,1,0,2,1,2,0,3] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem allowed419 : Allowed [0,0,1,1,0,2,1,2,1,3] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,1,0,2,1,2,1,3] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,1,0,2,1,2,1,3] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem part104 (r : List Nat) (hr : r ∈ Coverage.rows104) : r.length=10 ∧ Allowed r := by
  simp only [Coverage.rows104,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨rfl,allowed416⟩
  · exact ⟨rfl,allowed417⟩
  · exact ⟨rfl,allowed418⟩
  · exact ⟨rfl,allowed419⟩
end Erdos831.RankedPlane.Filters
