module

public import Erdos831.Filters.Data
public import Erdos831.FourCoverage.Part89

@[expose] public section
namespace Erdos831.RankedPlane.Filters
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
theorem allowed356 : Allowed [0,0,1,0,1,2,3,0,0,3] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![0,1,2,3,4] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 0) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  have h3 := face_access F H (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  exact G.quad_forbidden (x := named c 0) (named_injective c hc |>.ne (by decide : (0 : Fin 4) ≠ 3)) h0 h1 h2 h3
theorem allowed357 : Allowed [0,0,1,0,1,2,3,0,1,1] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![0,1,2,3,4] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 0) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  have h3 := face_access F H (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  exact G.quad_forbidden (x := named c 0) (named_injective c hc |>.ne (by decide : (0 : Fin 4) ≠ 3)) h0 h1 h2 h3
theorem allowed358 : Allowed [0,0,1,0,1,2,3,0,1,2] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![0,1,2,3,4] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 0) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  have h3 := face_access F H (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  exact G.quad_forbidden (x := named c 0) (named_injective c hc |>.ne (by decide : (0 : Fin 4) ≠ 3)) h0 h1 h2 h3
theorem allowed359 : Allowed [0,0,1,0,1,2,3,0,1,3] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![0,1,2,3,4] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 0) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  have h3 := face_access F H (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  exact G.quad_forbidden (x := named c 0) (named_injective c hc |>.ne (by decide : (0 : Fin 4) ≠ 3)) h0 h1 h2 h3
theorem part89 (r : List Nat) (hr : r ∈ Coverage.rows89) : r.length=10 ∧ Allowed r := by
  simp only [Coverage.rows89,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨rfl,allowed356⟩
  · exact ⟨rfl,allowed357⟩
  · exact ⟨rfl,allowed358⟩
  · exact ⟨rfl,allowed359⟩
end Erdos831.RankedPlane.Filters
