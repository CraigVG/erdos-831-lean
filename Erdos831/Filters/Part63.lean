module

public import Erdos831.Filters.Data
public import Erdos831.FourCoverage.Part63

@[expose] public section
namespace Erdos831.RankedPlane.Filters
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
theorem allowed252 : Allowed [0,0,0,0,1,2,3,2,1,1] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![0,1,2,3,4] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 0) (b := 1) (c := 4) (by decide) (by decide) (by decide)
  exact G.chord_forbidden (x := named c 0) h0 h1 h2
theorem allowed253 : Allowed [0,0,0,0,1,2,3,2,1,3] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![0,1,2,3,4] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 0) (b := 1) (c := 4) (by decide) (by decide) (by decide)
  exact G.chord_forbidden (x := named c 0) h0 h1 h2
theorem allowed254 : Allowed [0,0,0,0,1,2,3,2,3,0] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![0,1,2,3,4] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 0) (b := 1) (c := 4) (by decide) (by decide) (by decide)
  exact G.chord_forbidden (x := named c 0) h0 h1 h2
theorem allowed255 : Allowed [0,0,0,0,1,2,3,2,3,1] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![0,1,2,3,4] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 0) (b := 1) (c := 4) (by decide) (by decide) (by decide)
  exact G.chord_forbidden (x := named c 0) h0 h1 h2
theorem part63 (r : List Nat) (hr : r ∈ Coverage.rows63) : r.length=10 ∧ Allowed r := by
  simp only [Coverage.rows63,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨rfl,allowed252⟩
  · exact ⟨rfl,allowed253⟩
  · exact ⟨rfl,allowed254⟩
  · exact ⟨rfl,allowed255⟩
end Erdos831.RankedPlane.Filters
