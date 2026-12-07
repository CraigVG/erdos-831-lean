module

public import Erdos831.Filters.Data
public import Erdos831.FourCoverage.Part101

@[expose] public section
namespace Erdos831.RankedPlane.Filters
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
theorem allowed404 : Allowed [0,0,1,1,0,0,1,1,2,3] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![1,2,4,3,0] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 0) (b := 2) (c := 4) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 0) (b := 4) (c := 3) (by decide) (by decide) (by decide)
  have h3 := face_access F H (a := 0) (b := 3) (c := 1) (by decide) (by decide) (by decide)
  have h4 := face_access F H (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  have h5 := face_access F H (a := 4) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  exact G.cycle_forbidden (x := named c 0) (named_injective c hc |>.ne (by decide : (1 : Fin 4) ≠ 3)) h0 h1 h2 h3 h4 h5
theorem allowed405 : Allowed [0,0,1,1,0,0,1,2,2,3] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![1,2,4,3,0] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 0) (b := 2) (c := 4) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 0) (b := 4) (c := 3) (by decide) (by decide) (by decide)
  have h3 := face_access F H (a := 0) (b := 3) (c := 1) (by decide) (by decide) (by decide)
  have h4 := face_access F H (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  have h5 := face_access F H (a := 4) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  exact G.cycle_forbidden (x := named c 0) (named_injective c hc |>.ne (by decide : (1 : Fin 4) ≠ 3)) h0 h1 h2 h3 h4 h5
theorem allowed406 : Allowed [0,0,1,1,0,0,1,2,3,2] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![1,2,4,3,0] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 0) (b := 2) (c := 4) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 0) (b := 4) (c := 3) (by decide) (by decide) (by decide)
  have h3 := face_access F H (a := 0) (b := 3) (c := 1) (by decide) (by decide) (by decide)
  have h4 := face_access F H (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  have h5 := face_access F H (a := 4) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  exact G.cycle_forbidden (x := named c 0) (named_injective c hc |>.ne (by decide : (1 : Fin 4) ≠ 2)) h0 h1 h2 h3 h4 h5
theorem allowed407 : Allowed [0,0,1,1,0,0,2,2,3,3] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![1,2,4,3,0] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 0) (b := 2) (c := 4) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 0) (b := 4) (c := 3) (by decide) (by decide) (by decide)
  have h3 := face_access F H (a := 0) (b := 3) (c := 1) (by decide) (by decide) (by decide)
  have h4 := face_access F H (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  have h5 := face_access F H (a := 4) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  exact G.cycle_forbidden (x := named c 0) (named_injective c hc |>.ne (by decide : (2 : Fin 4) ≠ 3)) h0 h1 h2 h3 h4 h5
theorem part101 (r : List Nat) (hr : r ∈ Coverage.rows101) : r.length=10 ∧ Allowed r := by
  simp only [Coverage.rows101,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨rfl,allowed404⟩
  · exact ⟨rfl,allowed405⟩
  · exact ⟨rfl,allowed406⟩
  · exact ⟨rfl,allowed407⟩
end Erdos831.RankedPlane.Filters
