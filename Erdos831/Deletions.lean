module

public import Erdos831.LowerFive
public import Erdos831.Six
public import Erdos831.Seven

@[expose] public section

open EuclideanGeometry
namespace Erdos831

theorem circleRadii_mono_finset {P Q : Finset ℝ²} (h : P ⊆ Q) :
    circleRadii (P : Set ℝ²) ⊆ circleRadii (Q : Set ℝ²) := by
  rintro _ ⟨s,hs,rfl⟩
  refine ⟨s,?_,rfl⟩
  change 3 ≤ {p ∈ (Q : Set ℝ²) | p ∈ s}.ncard
  apply LE.le.trans (show 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard from hs)
  exact Set.ncard_le_ncard (fun _ hp => ⟨h hp.1,hp.2⟩)
    (Q.finite_toSet.subset fun _ hp => hp.1)

theorem numRadii_mono_finset {P Q : Finset ℝ²} (h : P ⊆ Q) :
    numRadii (P : Set ℝ²) ≤ numRadii (Q : Set ℝ²) :=
  Set.ncard_le_ncard (circleRadii_mono_finset h) (finite_circleRadii Q)

theorem generalPosition_subset {P Q : Finset ℝ²} (h : P ⊆ Q) (g : InGeneralPosition (Q : Set ℝ²)) :
    InGeneralPosition (P : Set ℝ²) := by
  exact ⟨fun _ ha _ hb _ hc => g.1 (h ha) (h hb) (h hc),fun T ht => g.2 T (ht.trans h)⟩

theorem all_five_deletions_use_four {P Q : Finset ℝ²} (sub : P ⊆ Q) (g : InGeneralPosition (Q : Set ℝ²))
    (c : P.card = 5) (few : numRadii (Q : Set ℝ²) ≤ 4) :
    circleRadii (P : Set ℝ²) = circleRadii (Q : Set ℝ²) := by
  have min := five_point_minimum _ c (generalPosition_subset sub g)
  exact Set.eq_of_subset_of_ncard_le (circleRadii_mono_finset sub) (few.trans min) (finite_circleRadii Q)

theorem minimum_four_for_large_config (Q : Finset ℝ²) (hq : 5 ≤ Q.card) (g : InGeneralPosition (Q : Set ℝ²)) :
    4 ≤ numRadii (Q : Set ℝ²) := by
  obtain ⟨P,sub,card⟩ := Finset.exists_subset_card_eq hq
  exact (five_point_minimum _ card (generalPosition_subset sub g)).trans (numRadii_mono_finset sub)

theorem lower_four {n : ℕ} (hn : 5 ≤ n) (Q : Finset ℝ²) (hq : Q.card = n) (g : InGeneralPosition (Q : Set ℝ²)) :
    4 ≤ h n := by
  let S := {k : ℕ | ∃ P : Finset ℝ², P.card = n ∧ InGeneralPosition (P : Set ℝ²) ∧ numRadii (P : Set ℝ²) = k}
  have ne : S.Nonempty := ⟨_,Q,hq,g,rfl⟩
  obtain ⟨P,card,gp,he⟩ := Nat.sInf_mem ne
  change 4 ≤ sInf S
  rw [← he]
  exact minimum_four_for_large_config P (card ▸ hn) gp

theorem four_le_h_six : 4 ≤ h 6 := lower_four (by decide) _ Six.properties.1 Six.properties.2.1
theorem four_le_h_seven : 4 ≤ h 7 := lower_four (by decide) _ Seven.properties.1 Seven.properties.2.1

#print axioms all_five_deletions_use_four
#print axioms four_le_h_six
#print axioms four_le_h_seven
end Erdos831
