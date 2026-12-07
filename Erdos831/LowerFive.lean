module

public import Erdos831.Five
public import Erdos831.OrbitCoverage
public import Erdos831.Reindex
public import Erdos831.ExceptionalWord
public import Erdos831.Charts.W0010120211
public import Erdos831.Charts.W0010122211
public import Erdos831.Charts.W0011021200
public import Erdos831.Charts.W0011021202
public import Erdos831.Charts.W0011021212
public import Erdos831.Charts.W0011021220
public import Erdos831.Charts.W0011122010

@[expose] public section

namespace Erdos831
open EuclideanGeometry Laurent

private theorem exceptional_canonical :
    ¬ Nonempty (Labelled [0,0,1,1,2,2,1,2,2,0]) := by
  rintro ⟨L⟩
  let f : Fin 10 → Fin 3 := ![0,0,1,1,2,2,1,2,2,0]
  have eq : (List.ofFn fun i => (f i).val) = [0,0,1,1,2,2,1,2,2,0] := by decide +kernel
  have H : (finFunctionFinEquiv f).val ∈ orbit Centers.word := by decide +kernel
  exact Centers.impossible (reindex_labelled (eq ▸ L) H)

private def covered (r : List Nat) : Prop := r ∈ toricCases.map Prod.fst ∨
    r = [0,0,1,0,1,2,0,2,1,1] ∨
    r = [0,0,1,0,1,2,2,2,1,1] ∨
    r = [0,0,1,1,0,2,1,2,0,0] ∨
    r = [0,0,1,1,0,2,1,2,0,2] ∨
    r = [0,0,1,1,0,2,1,2,1,2] ∨
    r = [0,0,1,1,0,2,1,2,2,0] ∨
    r = [0,0,1,1,1,2,2,0,1,0] ∨
    r = [0,0,1,1,2,2,1,2,2,0]
private instance (r : List Nat) : Decidable (covered r) := by dsimp [covered]; infer_instance
private theorem all_ok : representatives.all (fun r => decide (covered r)) = true := by decide +kernel

theorem five_point_minimum (P : Finset ℝ²) (card : P.card = 5) (gp : InGeneralPosition (P : Set ℝ²)) :
    4 ≤ numRadii (P : Set ℝ²) := by
  by_contra! small
  obtain ⟨f,⟨L⟩⟩ := name_triangles P gp card (by omega)
  obtain ⟨w,hw,ho⟩ := orbit_coverage f (labelled_legal L)
  obtain ⟨realized⟩ := reindex_labelled L ho
  have h : covered w := by
    dsimp [covered]
    exact of_decide_eq_true ((List.all_eq_true.mp all_ok) _ hw)
  rcases h with h | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact impossible_toric_word h ⟨realized⟩
  · exact geometric_0010120211 realized
  · exact geometric_0010122211 realized
  · exact geometric_0011021200 realized
  · exact geometric_0011021202 realized
  · exact geometric_0011021212 realized
  · exact geometric_0011021220 realized
  · exact geometric_0011122010 realized
  · exact exceptional_canonical ⟨realized⟩

theorem lower_five : 4 ≤ h 5 := by
  let S := {k : ℕ | ∃ P : Finset ℝ², P.card = 5 ∧ InGeneralPosition (P : Set ℝ²) ∧ numRadii (P : Set ℝ²) = k}
  have ne : S.Nonempty := ⟨_,Five.config,Five.card_config,Five.generalPosition,rfl⟩
  obtain ⟨P,card,gp,eq⟩ := Nat.sInf_mem ne
  change 4 ≤ sInf S
  rw [← eq]
  exact five_point_minimum P card gp

theorem h_five : h 5 = 4 := Nat.le_antisymm Five.upper_five lower_five
#print axioms lower_five
#print axioms h_five
end Erdos831
