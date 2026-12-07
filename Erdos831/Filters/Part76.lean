module

public import Erdos831.Filters.Data
public import Erdos831.FourCoverage.Part76

@[expose] public section
namespace Erdos831.RankedPlane.Filters
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
theorem allowed304 : Allowed [0,0,0,1,2,3,1,3,2,2] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![0,1,2,3,4] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 0) (b := 1) (c := 4) (by decide) (by decide) (by decide)
  exact G.chord_forbidden (x := named c 0) h0 h1 h2
theorem allowed305 : Allowed [0,0,0,1,2,3,2,3,1,0] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![0,1,2,3,4] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 0) (b := 1) (c := 4) (by decide) (by decide) (by decide)
  exact G.chord_forbidden (x := named c 0) h0 h1 h2
theorem allowed306 : Allowed [0,0,0,1,2,3,2,3,1,1] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![0,1,2,3,4] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 0) (b := 1) (c := 4) (by decide) (by decide) (by decide)
  exact G.chord_forbidden (x := named c 0) h0 h1 h2
theorem allowed307 : Allowed [0,0,1,0,1,2,0,1,2,3] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![4,0,1,2,3] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 4) (b := 0) (c := 1) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 4) (b := 0) (c := 2) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 4) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h3 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  exact G.quad_forbidden (x := named c 1) (named_injective c hc |>.ne (by decide : (1 : Fin 4) ≠ 0)) h0 h1 h2 h3
theorem part76 (r : List Nat) (hr : r ∈ Coverage.rows76) : r.length=10 ∧ Allowed r := by
  simp only [Coverage.rows76,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨rfl,allowed304⟩
  · exact ⟨rfl,allowed305⟩
  · exact ⟨rfl,allowed306⟩
  · exact ⟨rfl,allowed307⟩
end Erdos831.RankedPlane.Filters
