module

public import Erdos831.Filters.Data
public import Erdos831.FourCoverage.Part103

@[expose] public section
namespace Erdos831.RankedPlane.Filters
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
theorem allowed412 : Allowed [0,0,1,1,0,1,1,2,3,2] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,1,0,1,1,2,3,2] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,1,0,1,1,2,3,2] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem allowed413 : Allowed [0,0,1,1,0,1,1,2,3,3] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,1,0,1,1,2,3,3] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,1,0,1,1,2,3,3] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem allowed414 : Allowed [0,0,1,1,0,1,2,2,3,3] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,1,0,1,2,2,3,3] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,1,0,1,2,2,3,3] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem allowed415 : Allowed [0,0,1,1,0,1,2,3,2,3] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,1,0,1,2,3,2,3] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,1,0,1,2,3,2,3] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem part103 (r : List Nat) (hr : r ∈ Coverage.rows103) : r.length=10 ∧ Allowed r := by
  simp only [Coverage.rows103,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨rfl,allowed412⟩
  · exact ⟨rfl,allowed413⟩
  · exact ⟨rfl,allowed414⟩
  · exact ⟨rfl,allowed415⟩
end Erdos831.RankedPlane.Filters
