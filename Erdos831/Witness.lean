import Erdos831.Geometry

open EuclideanGeometry
namespace Erdos831

/-- Conditions on an indexed configuration, expressed entirely in real coordinates. -/
theorem upper_of_coordinates {n m : ℕ} (p : Fin n → ℝ²) (q : Fin m → ℝ)
    (inj : Function.Injective p)
    (tri : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det (p i) (p j) (p k) ≠ 0)
    (quad : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      edgeSq (p i) (p j) * det (p i) (p k) (p l) -
      edgeSq (p i) (p k) * det (p i) (p j) (p l) +
      edgeSq (p i) (p l) * det (p i) (p j) (p k) ≠ 0)
    (rad : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∃ t,
      4 * det (p i) (p j) (p k)^2 * q t =
      edgeSq (p i) (p j) * edgeSq (p i) (p k) * edgeSq (p j) (p k)) : h n ≤ m := by
  classical
  let P := Finset.univ.image p
  have mem {a : ℝ²} : a ∈ P ↔ ∃ i, p i = a := by simp [P]
  have gp : InGeneralPosition (P : Set ℝ²) := by
    constructor
    · intro a ha b hb c hc ab bc ac col
      obtain ⟨i,rfl⟩ := mem.mp ha
      obtain ⟨j,rfl⟩ := mem.mp hb
      obtain ⟨k,rfl⟩ := mem.mp hc
      exact tri i j k (ab ∘ congrArg p) (ac ∘ congrArg p) (bc ∘ congrArg p) (det_of_collinear _ _ _ col)
    · intro T sub card ⟨o,r,hs⟩
      obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := Set.ncard_eq_four.mp card
      obtain ⟨i,rfl⟩ := mem.mp (sub (show a ∈ _ by simp))
      obtain ⟨j,rfl⟩ := mem.mp (sub (show b ∈ _ by simp))
      obtain ⟨k,rfl⟩ := mem.mp (sub (show c ∈ _ by simp))
      obtain ⟨l,rfl⟩ := mem.mp (sub (show d ∈ _ by simp))
      exact quad i j k l (ab ∘ congrArg p) (ac ∘ congrArg p) (ad ∘ congrArg p)
        (bc ∘ congrArg p) (bd ∘ congrArg p) (cd ∘ congrArg p)
        (circleDet_of_sphere (hs _ (by simp)) (hs _ (by simp)) (hs _ (by simp)) (hs _ (by simp)))
  apply (h_le P (by simp [P,Finset.card_image_of_injective _ inj]) gp).trans
  let R := Finset.univ.image (fun t => Real.sqrt (q t))
  have sub : circleRadii (P : Set ℝ²) ⊆ (R : Set ℝ) := by
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := (Set.two_lt_ncard_iff
      (P.finite_toSet.subset fun _ h => h.1)).mp hs
    obtain ⟨i,rfl⟩ := mem.mp ha.1
    obtain ⟨j,rfl⟩ := mem.mp hb.1
    obtain ⟨k,rfl⟩ := mem.mp hc.1
    have ij := ab ∘ congrArg p
    have ik := ac ∘ congrArg p
    have jk := bc ∘ congrArg p
    obtain ⟨t,ht⟩ := rad i j k ij ik jk
    have he := radius_identity (mem_sphere.mp ha.2) (mem_sphere.mp hb.2) (mem_sphere.mp hc.2)
    have hd := tri i j k ij ik jk
    have hr : s.radius^2 = q t := mul_left_cancel₀ (by positivity) (he.trans ht.symm)
    exact Finset.mem_image.mpr ⟨t,Finset.mem_univ _,hr ▸ Real.sqrt_sq
      (show 0 ≤ s.radius by rw [← mem_sphere.mp ha.2]; exact dist_nonneg)⟩
  exact (Set.ncard_le_ncard sub R.finite_toSet).trans (by
    rw [Set.ncard_coe_finset]; exact Finset.card_image_le.trans (by simp))
end Erdos831
