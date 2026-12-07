module

public import Erdos831.Filters.Data
public import Erdos831.FourCoverage.Part127

@[expose] public section
namespace Erdos831.RankedPlane.Filters
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
theorem allowed508 : Allowed [0,0,1,2,0,3,2,3,0,1] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,2,0,3,2,3,0,1] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,2,0,3,2,3,0,1] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem allowed509 : Allowed [0,0,1,2,0,3,2,3,2,1] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,2,0,3,2,3,2,1] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,2,0,3,2,3,2,1] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem allowed510 : Allowed [0,0,1,2,0,3,3,3,2,1] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,2,0,3,3,3,2,1] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,2,0,3,3,3,2,1] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem allowed511 : Allowed [0,0,1,2,1,3,3,2,2,0] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,2,1,3,3,2,2,0] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,2,1,3,3,2,2,0] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem part127 (r : List Nat) (hr : r ∈ Coverage.rows127) : r.length=10 ∧ Allowed r := by
  simp only [Coverage.rows127,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨rfl,allowed508⟩
  · exact ⟨rfl,allowed509⟩
  · exact ⟨rfl,allowed510⟩
  · exact ⟨rfl,allowed511⟩
end Erdos831.RankedPlane.Filters
