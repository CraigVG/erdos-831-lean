module

public import Erdos831.Filters.Data
public import Erdos831.FourCoverage.Part27

@[expose] public section
namespace Erdos831.RankedPlane.Filters
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
theorem allowed108 : Allowed [0,0,1,0,1,2,0,2,1,2] := by
  intro F c hc H
  exfalso
  obtain ⟨i,hi⟩ := fits_surjective F (w := renamed [0,0,1,0,1,2,0,2,1,2] c) (by simp [renamed]) (renamed_lt c hc _) H (named c 3)
  have bound : ∀ j : Fin 10, Fin.ofNat 4 ([0,0,1,0,1,2,0,2,1,2] : List Nat)[j.val]! ≠ (3:Fin 4) := by decide +kernel
  have same : ∀ j : Fin 10, Fin.ofNat 4 (renamed [0,0,1,0,1,2,0,2,1,2] c)[j.val]! = named c (Fin.ofNat 4 ([0,0,1,0,1,2,0,2,1,2]:List Nat)[j.val]!) := by intro j; fin_cases j <;> rfl
  exact bound i (named_injective c hc ((same i).symm.trans hi))
theorem allowed109 : Allowed [0,0,1,0,1,2,1,0,0,0] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![0,1,2,3,4] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 0) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  have h3 := face_access F H (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  exact G.quad_forbidden (x := named c 0) (named_injective c hc |>.ne (by decide : (0 : Fin 4) ≠ 1)) h0 h1 h2 h3
theorem allowed110 : Allowed [0,0,1,0,1,2,1,0,0,1] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![0,1,2,3,4] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 0) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  have h3 := face_access F H (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  exact G.quad_forbidden (x := named c 0) (named_injective c hc |>.ne (by decide : (0 : Fin 4) ≠ 1)) h0 h1 h2 h3
theorem allowed111 : Allowed [0,0,1,0,1,2,1,0,0,2] := by
  intro F c hc H
  exfalso
  let v := tablePerm (![0,1,2,3,4] : Fin 5 → Fin 5) (by decide +kernel)
  let G := F.reindex v
  have h0 := face_access F H (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := face_access F H (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
  have h2 := face_access F H (a := 0) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  have h3 := face_access F H (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  exact G.quad_forbidden (x := named c 0) (named_injective c hc |>.ne (by decide : (0 : Fin 4) ≠ 1)) h0 h1 h2 h3
theorem part27 (r : List Nat) (hr : r ∈ Coverage.rows27) : r.length=10 ∧ Allowed r := by
  simp only [Coverage.rows27,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨rfl,allowed108⟩
  · exact ⟨rfl,allowed109⟩
  · exact ⟨rfl,allowed110⟩
  · exact ⟨rfl,allowed111⟩
end Erdos831.RankedPlane.Filters
