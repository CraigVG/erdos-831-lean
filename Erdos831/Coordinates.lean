module

public import Erdos831.Labelled

@[expose] public section

namespace Erdos831.Laurent
open Direction EuclideanGeometry
noncomputable section

def zx (p : Nat → ℝ²) (i : Nat) := z (p 0) (p i)/z (p 0) (p 1)
def wy (p : Nat → ℝ²) (i : Nat) := w (p 0) (p i)/w (p 0) (p 1)
theorem z_diff (a b c : ℝ²) : z a c-z a b = z b c := by
  apply Complex.ext <;> simp [z] <;> ring
theorem w_diff (a b c : ℝ²) : w a c-w a b = w b c := by
  apply Complex.ext <;> simp [w] <;> ring

theorem zx_diff (p : Nat → ℝ²) (i j : Nat) : zx p j-zx p i = z (p i) (p j)/z (p 0) (p 1) := by
  rw [zx,zx,← sub_div,z_diff]
theorem wy_diff (p : Nat → ℝ²) (i j : Nat) : wy p j-wy p i = w (p i) (p j)/w (p 0) (p 1) := by
  rw [wy,wy,← sub_div,w_diff]
theorem normSlope_diff (p : Nat → ℝ²) (i j : Nat) :
    normSlope p i j = (wy p j-wy p i)/(zx p j-zx p i) := by
  rw [zx_diff,wy_diff,normSlope,slope,slope]
  ring_nf

theorem recover_z {word} (L : Labelled word) {i : Nat} (hi : i<5) (i0 : 0≠i) (i1 : 1≠i) :
    zx L.p i = (1-normSlope L.p 1 i)/(normSlope L.p 0 i-normSlope L.p 1 i) := by
  have E := L.inj 0 1 (by decide) (by decide) (by decide)
  have U := z_ne (L.inj _ _ (by decide) hi i0)
  have V := z_ne (L.inj _ _ (by decide) hi i1)
  have D := det_ne_of_not_collinear (L.noncol _ _ _ (by decide) (by decide) hi (by decide) i0 i1)
  have hne : normSlope L.p 0 i-normSlope L.p 1 i ≠ 0 := by
    unfold normSlope
    rw [← sub_div,diff (L.inj _ _ (by decide) hi i0) (L.inj _ _ (by decide) hi i1)]
    exact div_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr D)) (mul_ne_zero U V)) (slope_ne E)
  apply (eq_div_iff hne).mpr
  have hz0 : zx L.p 0 = 0 := by unfold zx; rw [show z (L.p 0) (L.p 0) = 0 by apply Complex.ext <;> simp [z],zero_div]
  have hw0 : wy L.p 0 = 0 := by unfold wy; rw [show w (L.p 0) (L.p 0) = 0 by apply Complex.ext <;> simp [w],zero_div]
  have hz1 : zx L.p 1 = 1 := div_self (z_ne E)
  have hw1 : wy L.p 1 = 1 := div_self (w_ne E)
  have eqn (j : Nat) (hj : j<5) (ji : j≠i) :
      normSlope L.p j i * (zx L.p i-zx L.p j) = wy L.p i-wy L.p j := by
    have hn : zx L.p i-zx L.p j ≠ 0 := by
      rw [zx_diff]; exact div_ne_zero (z_ne (L.inj _ _ hj hi ji)) (z_ne E)
    rw [normSlope_diff,div_mul_cancel₀ _ hn]
  have A := eqn 0 (by decide) i0
  have B := eqn 1 (by decide) i1
  rw [hz0,hw0,sub_zero,sub_zero] at A
  rw [hz1,hw1] at B
  linear_combination A-B

theorem consistency {word} (L : Labelled word) {i j k l : Nat} (hi : i<5) (hj : j<5) (hk : k<5) (hl : l<5)
    (ij : i≠j) (ik : i≠k) (il : i≠l) (jk : j≠k) (jl : j≠l) (kl : k≠l) :
    (normSlope L.p i k-normSlope L.p k l)*(normSlope L.p i j-normSlope L.p j k)*
      (normSlope L.p i l-normSlope L.p j l) =
    (normSlope L.p i l-normSlope L.p k l)*(normSlope L.p i j-normSlope L.p j l)*
      (normSlope L.p i k-normSlope L.p j k) := by
  have ne {a b : Nat} (ha : a<5) (hb : b<5) (ab : a≠b) : zx L.p b-zx L.p a ≠ 0 := by
    rw [zx_diff]; exact div_ne_zero (z_ne (L.inj _ _ ha hb ab))
      (z_ne (L.inj 0 1 (by decide) (by decide) (by decide)))
  simp only [normSlope_diff]
  field_simp [ne hi hj ij,ne hi hk ik,ne hi hl il,ne hj hk jk,ne hj hl jl,ne hk hl kl]
  ring

def radiusForm (p : Nat → ℝ²) (i j k : Nat) :=
  -normSlope p i j*normSlope p i k*normSlope p j k*(zx p i-zx p j)^2 /
    (normSlope p i k-normSlope p j k)^2

theorem radiusForm_eq {word} (L : Labelled word) {i j k t : Nat} (hi : i<5) (hj : j<5) (hk : k<5)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (ht : t<10)
    (h₁ : i ∈ triples[t]!) (h₂ : j ∈ triples[t]!) (h₃ : k ∈ triples[t]!) :
    radiusForm L.p i j k * (slope (L.p 0) (L.p 1)*(z (L.p 0) (L.p 1))^2) =
      ((L.sphere t).radius:ℂ)^2 := by
  have A := L.inj _ _ hi hj ij
  have B := L.inj _ _ hi hk ik
  have C := L.inj _ _ hj hk jk
  have E := L.inj 0 1 (by decide) (by decide) (by decide)
  have H := slope_radius A B C (L.mem _ _ ht h₁) (L.mem _ _ ht h₂) (L.mem _ _ ht h₃)
  have D := det_ne_of_not_collinear (L.noncol _ _ _ hi hj hk ij ik jk)
  have nz : slope (L.p i) (L.p k)-slope (L.p j) (L.p k) ≠ 0 := by
    rw [diff B C]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr D)) (mul_ne_zero (z_ne B) (z_ne C))
  unfold radiusForm normSlope
  rw [← sub_div]
  rw [show zx L.p i-zx L.p j = -(zx L.p j-zx L.p i) by ring, zx_diff]
  field_simp [slope_ne E,z_ne E,nz]
  linear_combination -H
end
end Erdos831.Laurent
