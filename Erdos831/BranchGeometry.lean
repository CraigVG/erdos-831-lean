module

public import Erdos831.Coordinates

@[expose] public section

namespace Erdos831.Laurent
open EuclideanGeometry Direction
noncomputable section

theorem normSlope_comm (p : Nat → ℝ²) (i j : Nat) : normSlope p i j = normSlope p j i := by
  unfold normSlope; rw [slope_comm (p i) (p j)]

theorem direction_distinct {word} (L : Labelled word) {i j k : Nat} (hi : i<5) (hj : j<5) (hk : k<5)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) : normSlope L.p i j - normSlope L.p i k ≠ 0 := by
  rw [normSlope,normSlope,← sub_div]
  exact div_ne_zero (sub_ne_zero.mpr (slope_guard (L.inj _ _ hi hj ij) (L.inj _ _ hi hk ik)
    (det_ne_of_not_collinear (L.noncol _ _ _ hi hj hk ij ik jk))))
    (slope_ne (L.inj 0 1 (by decide) (by decide) (by decide)))

theorem cross_distinct {word} (L : Labelled word) {i j k l : Nat}
    (hi : i<5) (hj : j<5) (hk : k<5) (hl : l<5)
    (ij : i≠j) (ik : i≠k) (il : i≠l) (jk : j≠k) (jl : j≠l) (kl : k≠l) :
    normSlope L.p i k*normSlope L.p j l - normSlope L.p i l*normSlope L.p j k ≠ 0 := by
  have N := circle_guard (L.inj _ _ hi hk ik) (L.inj _ _ hi hl il) (L.inj _ _ hj hk jk)
    (L.inj _ _ hj hl jl) (incircle_ne (L.noncol _ _ _ hi hj hk ij ik jk)
    (L.noncyc _ _ _ _ hi hj hk hl ij ik il jk jl kl))
  have hn := slope_ne (L.inj 0 1 (by decide) (by decide) (by decide))
  intro z
  apply N
  unfold normSlope at z
  field_simp [hn] at z
  linear_combination z

theorem radius_join {word} (L : Labelled word) {a b c i j k t u : Nat}
    (valid : a<5 ∧ b<5 ∧ c<5 ∧ i<5 ∧ j<5 ∧ k<5 ∧ t<10 ∧ u<10 ∧
      a≠b ∧ a≠c ∧ b≠c ∧ i≠j ∧ i≠k ∧ j≠k ∧ a∈triples[t]! ∧ b∈triples[t]! ∧ c∈triples[t]! ∧
      i∈triples[u]! ∧ j∈triples[u]! ∧ k∈triples[u]! ∧ word[t]! = word[u]!) :
    radiusForm L.p a b c = radiusForm L.p i j k := by
  obtain ⟨ha,hb,hc,hi,hj,hk,ht,hu,ab,ac,bc,ij,ik,jk,at',bt,ct,iu,ju,ku,same⟩ := valid
  have A := radiusForm_eq L ha hb hc ab ac bc ht at' bt ct
  have B := radiusForm_eq L hi hj hk ij ik jk hu iu ju ku
  rw [L.radii _ _ ht hu same] at A
  have nz := L.inj 0 1 (by decide) (by decide) (by decide)
  exact mul_right_cancel₀ (mul_ne_zero (slope_ne nz) (pow_ne_zero _ (z_ne nz))) (A.trans B.symm)

theorem zx_zero (p : Nat → ℝ²) : zx p 0 = 0 := by
  unfold zx; rw [show z (p 0) (p 0) = 0 by apply Complex.ext <;> simp [z],zero_div]
theorem zx_one {word} (L : Labelled word) : zx L.p 1 = 1 := div_self (z_ne (L.inj 0 1 (by decide) (by decide) (by decide)))

theorem chart_entry {x : Fin 9 → ℂ} (nz : ∀ i, x i ≠ 0) {rs : List Rel}
    (valid : ∀ r ∈ rs, Holds (mon x) r) {a v : V} {b : Bool} (coeff : List ℤ)
    (ok : derives rs coeff (a-v,b)) : mon x a = signed b * mon x v := by
  have eq := derives_sound (mon_evaluation _ nz) ok valid
  change mon x (a-v) = signed b at eq
  rw [mon_sub nz] at eq
  exact (div_eq_iff (Finset.prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero _ (nz i)))).mp eq
theorem mon_nine (x : Fin 9 → ℂ) (v : V) : mon x v = x 0 ^ v 0 * (x 1 ^ v 1 * (x 2 ^ v 2 * (x 3 ^ v 3 * (x 4 ^ v 4 * (x 5 ^ v 5 * (x 6 ^ v 6 * (x 7 ^ v 7 * (x 8 ^ v 8 * (1))))))))) := by
  simp only [mon,Fin.prod_univ_succ,Fin.prod_univ_zero]
  rfl

/-- Cross-multiplied identities used by the generated rational-function proofs. -/
theorem frac_add {a b c d u v : ℂ} (hb : b≠0) (hd : d≠0) (hv : v≠0)
    (h : (a*d+b*c)*v=u*(b*d)) : a/b+c/d=u/v := by
  rw [div_add_div a c hb hd]; exact (div_eq_div_iff (mul_ne_zero hb hd) hv).mpr h
theorem frac_sub {a b c d u v : ℂ} (hb : b≠0) (hd : d≠0) (hv : v≠0)
    (h : (a*d-b*c)*v=u*(b*d)) : a/b-c/d=u/v := by
  rw [div_sub_div a c hb hd]; exact (div_eq_div_iff (mul_ne_zero hb hd) hv).mpr h
theorem frac_mul {a b c d u v : ℂ} (hb : b≠0) (hd : d≠0) (hv : v≠0)
    (h : (a*c)*v=u*(b*d)) : a/b*(c/d)=u/v := by
  rw [div_mul_div_comm]; exact (div_eq_div_iff (mul_ne_zero hb hd) hv).mpr h
theorem frac_div {a b c d u v : ℂ} (hb : b≠0) (hc : c≠0) (hv : v≠0)
    (h : (a*d)*v=u*(b*c)) : a/b/(c/d)=u/v := by
  rw [div_eq_mul_inv (a/b),inv_div,div_mul_div_comm]
  exact (div_eq_div_iff (mul_ne_zero hb hc) hv).mpr h
theorem frac_sq {a b u v : ℂ} (hb : b≠0) (hv : v≠0)
    (h : a^2*v=u*b^2) : (a/b)^2=u/v := by
  rw [div_pow]; exact (div_eq_div_iff (pow_ne_zero _ hb) hv).mpr h
theorem frac_neg {a b u v : ℂ} (hb : b≠0) (hv : v≠0)
    (h : -a*v=u*b) : -(a/b)=u/v := by
  rw [← neg_div]; exact (div_eq_div_iff hb hv).mpr h

end
end Erdos831.Laurent
