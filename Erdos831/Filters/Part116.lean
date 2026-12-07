module

public import Erdos831.Filters.Data
public import Erdos831.FourCoverage.Part116

@[expose] public section
namespace Erdos831.RankedPlane.Filters
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
theorem allowed464 : Allowed [0,0,1,1,1,2,2,0,3,3] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,1,1,2,2,0,3,3] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,1,1,2,2,0,3,3] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem allowed465 : Allowed [0,0,1,1,1,2,2,2,0,3] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,1,1,2,2,2,0,3] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,1,1,2,2,2,0,3] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem allowed466 : Allowed [0,0,1,1,1,2,2,2,3,0] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,1,1,2,2,2,3,0] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,1,1,2,2,2,3,0] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem allowed467 : Allowed [0,0,1,1,1,2,2,2,3,3] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,1,1,2,2,2,3,3] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,1,1,2,2,2,3,3] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem part116 (r : List Nat) (hr : r ∈ Coverage.rows116) : r.length=10 ∧ Allowed r := by
  simp only [Coverage.rows116,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨rfl,allowed464⟩
  · exact ⟨rfl,allowed465⟩
  · exact ⟨rfl,allowed466⟩
  · exact ⟨rfl,allowed467⟩
end Erdos831.RankedPlane.Filters
