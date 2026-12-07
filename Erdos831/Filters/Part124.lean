module

public import Erdos831.Filters.Data
public import Erdos831.FourCoverage.Part124

@[expose] public section
namespace Erdos831.RankedPlane.Filters
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
theorem allowed496 : Allowed [0,0,1,1,2,2,3,0,2,3] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,1,2,2,3,0,2,3] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,1,2,2,3,0,2,3] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem allowed497 : Allowed [0,0,1,1,2,3,1,3,2,0] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,1,2,3,1,3,2,0] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,1,2,3,1,3,2,0] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem allowed498 : Allowed [0,0,1,1,2,3,2,0,0,3] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![0,2,4,3,1] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 1) (b := 0) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 1) (b := 2) (c := 4) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 1) (b := 4) (c := 3) (by decide) (by decide) (by decide)
  have h3 := face_access F H (a := 1) (b := 3) (c := 0) (by decide) (by decide) (by decide)
  have h4 := face_access F H (a := 0) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  have h5 := face_access F H (a := 4) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  exact G.cycle_forbidden (x := named c 0) (named_injective c hc |>.ne (by decide : (1 : Fin 4) ≠ 3)) h0 h1 h2 h3 h4 h5
theorem allowed499 : Allowed [0,0,1,1,2,3,2,1,2,0] := by
  intro F c hc H
  have h : (Laurent.perms 4).all (fun c => decide (renamed [0,0,1,1,2,3,2,1,2,0] c ∈ Join.inputs ∨ Join.pack4 (renamed [0,0,1,1,2,3,2,1,2,0] c) ∈ rejected)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)
theorem part124 (r : List Nat) (hr : r ∈ Coverage.rows124) : r.length=10 ∧ Allowed r := by
  simp only [Coverage.rows124,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨rfl,allowed496⟩
  · exact ⟨rfl,allowed497⟩
  · exact ⟨rfl,allowed498⟩
  · exact ⟨rfl,allowed499⟩
end Erdos831.RankedPlane.Filters
