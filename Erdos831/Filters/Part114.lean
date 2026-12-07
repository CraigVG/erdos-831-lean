module

public import Erdos831.Filters.Data
public import Erdos831.FourCoverage.Part114

@[expose] public section
namespace Erdos831.RankedPlane.Filters
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
theorem allowed456 : Allowed [0,0,1,1,1,2,1,2,3,3] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,1,1,2,1,2,3,3] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,1,1,2,1,2,3,3] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem allowed457 : Allowed [0,0,1,1,1,2,1,3,1,2] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![0,2,3,1,4] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 2) (b := 3) (c := 1) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 3) (b := 1) (c := 4) (by decide) (by decide) (by decide)
  have h3 := face_access F H (a := 1) (b := 4) (c := 0) (by decide) (by decide) (by decide)
  have h4 := face_access F H (a := 4) (b := 0) (c := 2) (by decide) (by decide) (by decide)
  exact G.pentagon_forbidden (x := named c 1) h0 h1 h2 h3 h4
theorem allowed458 : Allowed [0,0,1,1,1,2,1,3,2,3] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,1,1,2,1,3,2,3] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,1,1,2,1,3,2,3] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem allowed459 : Allowed [0,0,1,1,1,2,1,3,3,2] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,1,1,2,1,3,3,2] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,1,1,2,1,3,3,2] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem part114 (r : List Nat) (hr : r ∈ Coverage.rows114) : r.length=10 ∧ Allowed r := by
  simp only [Coverage.rows114,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨rfl,allowed456⟩
  · exact ⟨rfl,allowed457⟩
  · exact ⟨rfl,allowed458⟩
  · exact ⟨rfl,allowed459⟩
end Erdos831.RankedPlane.Filters
