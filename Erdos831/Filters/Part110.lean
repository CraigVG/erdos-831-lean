module

public import Erdos831.Filters.Data
public import Erdos831.FourCoverage.Part110

@[expose] public section
namespace Erdos831.RankedPlane.Filters
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
theorem allowed440 : Allowed [0,0,1,1,0,2,2,3,1,0] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,1,0,2,2,3,1,0] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,1,0,2,2,3,1,0] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem allowed441 : Allowed [0,0,1,1,0,2,2,3,1,1] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,1,0,2,2,3,1,1] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,1,0,2,2,3,1,1] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem allowed442 : Allowed [0,0,1,1,0,2,2,3,1,2] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,1,0,2,2,3,1,2] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,1,0,2,2,3,1,2] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem allowed443 : Allowed [0,0,1,1,0,2,2,3,1,3] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,1,0,2,2,3,1,3] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,1,0,2,2,3,1,3] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem part110 (r : List Nat) (hr : r ∈ Coverage.rows110) : r.length=10 ∧ Allowed r := by
  simp only [Coverage.rows110,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨rfl,allowed440⟩
  · exact ⟨rfl,allowed441⟩
  · exact ⟨rfl,allowed442⟩
  · exact ⟨rfl,allowed443⟩
end Erdos831.RankedPlane.Filters
