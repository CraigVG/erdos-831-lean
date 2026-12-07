module

public import Erdos831.Filters.Data
public import Erdos831.FourCoverage.Part22

@[expose] public section
namespace Erdos831.RankedPlane.Filters
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
theorem allowed88 : Allowed [0,0,0,0,1,2,1,2,1,1] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![0,1,2,3,4] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 0) (b := 1) (c := 4) (by decide) (by decide) (by decide)
  exact G.chord_forbidden (x := named c 0) h0 h1 h2
theorem allowed89 : Allowed [0,0,0,0,1,2,1,2,1,2] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![0,1,2,3,4] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 0) (b := 1) (c := 4) (by decide) (by decide) (by decide)
  exact G.chord_forbidden (x := named c 0) h0 h1 h2
theorem allowed90 : Allowed [0,0,0,0,1,2,1,2,2,0] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![0,1,2,3,4] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 0) (b := 1) (c := 4) (by decide) (by decide) (by decide)
  exact G.chord_forbidden (x := named c 0) h0 h1 h2
theorem allowed91 : Allowed [0,0,0,0,1,2,1,2,2,1] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![0,1,2,3,4] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 0) (b := 1) (c := 4) (by decide) (by decide) (by decide)
  exact G.chord_forbidden (x := named c 0) h0 h1 h2
theorem part22 (r : List Nat) (hr : r ∈ Coverage.rows22) : r.length=10 ∧ Allowed r := by
  simp only [Coverage.rows22,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨rfl,allowed88⟩
  · exact ⟨rfl,allowed89⟩
  · exact ⟨rfl,allowed90⟩
  · exact ⟨rfl,allowed91⟩
end Erdos831.RankedPlane.Filters
