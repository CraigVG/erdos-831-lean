module

public import Erdos831.Filters.Data
public import Erdos831.FourCoverage.Part35

@[expose] public section
namespace Erdos831.RankedPlane.Filters
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
theorem allowed140 : Allowed [0,0,1,1,1,2,2,0,1,0] := by
  intro F c hc H
  exfalso
  obtain ⟨i,hi⟩ := fits_surjective F (w := renamed [0,0,1,1,1,2,2,0,1,0] c) (by simp [renamed]) (renamed_lt c hc _) H (named c 3)
  have bound : ∀ j : Fin 10, Fin.ofNat 4 ([0,0,1,1,1,2,2,0,1,0] : List Nat)[j.val]! ≠ (3:Fin 4) := by decide +kernel
  have same : ∀ j : Fin 10, Fin.ofNat 4 (renamed [0,0,1,1,1,2,2,0,1,0] c)[j.val]! = named c (Fin.ofNat 4 ([0,0,1,1,1,2,2,0,1,0]:List Nat)[j.val]!) := by intro j; fin_cases j <;> rfl
  exact bound i (named_injective c hc ((same i).symm.trans hi))
theorem allowed141 : Allowed [0,0,1,1,2,2,1,2,2,0] := by
  intro F c hc H
  exfalso
  obtain ⟨i,hi⟩ := fits_surjective F (w := renamed [0,0,1,1,2,2,1,2,2,0] c) (by simp [renamed]) (renamed_lt c hc _) H (named c 3)
  have bound : ∀ j : Fin 10, Fin.ofNat 4 ([0,0,1,1,2,2,1,2,2,0] : List Nat)[j.val]! ≠ (3:Fin 4) := by decide +kernel
  have same : ∀ j : Fin 10, Fin.ofNat 4 (renamed [0,0,1,1,2,2,1,2,2,0] c)[j.val]! = named c (Fin.ofNat 4 ([0,0,1,1,2,2,1,2,2,0]:List Nat)[j.val]!) := by intro j; fin_cases j <;> rfl
  exact bound i (named_injective c hc ((same i).symm.trans hi))
theorem allowed142 : Allowed [0,0,0,0,0,0,0,1,2,3] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![0,1,2,3,4] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 0) (b := 1) (c := 4) (by decide) (by decide) (by decide)
  exact G.chord_forbidden (x := named c 0) h0 h1 h2
theorem allowed143 : Allowed [0,0,0,0,0,0,1,1,2,3] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![0,1,2,3,4] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 0) (b := 1) (c := 4) (by decide) (by decide) (by decide)
  exact G.chord_forbidden (x := named c 0) h0 h1 h2
theorem part35 (r : List Nat) (hr : r ∈ Coverage.rows35) : r.length=10 ∧ Allowed r := by
  simp only [Coverage.rows35,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨rfl,allowed140⟩
  · exact ⟨rfl,allowed141⟩
  · exact ⟨rfl,allowed142⟩
  · exact ⟨rfl,allowed143⟩
end Erdos831.RankedPlane.Filters
