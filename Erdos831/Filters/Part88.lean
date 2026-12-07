module

public import Erdos831.Filters.Data
public import Erdos831.FourCoverage.Part88

@[expose] public section
namespace Erdos831.RankedPlane.Filters
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
theorem allowed352 : Allowed [0,0,1,0,1,2,2,3,3,3] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![0,1,2,3,4] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 0) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  have h3 := face_access F H (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  exact G.quad_forbidden (x := named c 0) (named_injective c hc |>.ne (by decide : (0 : Fin 4) ≠ 2)) h0 h1 h2 h3
theorem allowed353 : Allowed [0,0,1,0,1,2,3,0,0,0] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![0,1,2,3,4] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 0) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  have h3 := face_access F H (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  exact G.quad_forbidden (x := named c 0) (named_injective c hc |>.ne (by decide : (0 : Fin 4) ≠ 3)) h0 h1 h2 h3
theorem allowed354 : Allowed [0,0,1,0,1,2,3,0,0,1] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![0,1,2,3,4] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 0) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  have h3 := face_access F H (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  exact G.quad_forbidden (x := named c 0) (named_injective c hc |>.ne (by decide : (0 : Fin 4) ≠ 3)) h0 h1 h2 h3
theorem allowed355 : Allowed [0,0,1,0,1,2,3,0,0,2] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![0,1,2,3,4] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 0) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  have h3 := face_access F H (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  exact G.quad_forbidden (x := named c 0) (named_injective c hc |>.ne (by decide : (0 : Fin 4) ≠ 3)) h0 h1 h2 h3
theorem part88 (r : List Nat) (hr : r ∈ Coverage.rows88) : r.length=10 ∧ Allowed r := by
  simp only [Coverage.rows88,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨rfl,allowed352⟩
  · exact ⟨rfl,allowed353⟩
  · exact ⟨rfl,allowed354⟩
  · exact ⟨rfl,allowed355⟩
end Erdos831.RankedPlane.Filters
