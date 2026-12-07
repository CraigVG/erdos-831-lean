module

public import Erdos831.Directions
public import Mathlib.Analysis.Complex.Angle

@[expose] public section

open EuclideanGeometry Real
open Erdos831.Direction
namespace Erdos831.PencilGeometry

noncomputable def turn (p a b : ℝ²) := (z p b / z p a).arg / π

private theorem image (p a : ℝ²) :
    Complex.orthonormalBasisOneI.repr.symm (a - p) = z p a := by
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]
  apply Complex.ext <;> simp [z]

theorem unsigned (p a b : ℝ²) (ha : p ≠ a) (hb : p ≠ b) :
    |turn p a b| = angle a p b / π := by
  unfold turn
  rw [abs_div,abs_of_pos pi_pos,← Complex.angle_eq_abs_arg (z_ne hb) (z_ne ha)]
  apply congrArg (· / π)
  rw [← image p b,← image p a]
  exact (Complex.orthonormalBasisOneI.repr.symm.toLinearIsometry.angle_map (b-p) (a-p)).trans
    (angle_comm b p a)

theorem negative (p a b : ℝ²) (ha : p ≠ a) : turn p a b < 0 ↔ det p a b < 0 := by
  unfold turn
  rw [div_lt_iff₀ pi_pos,zero_mul, Complex.arg_neg_iff, Complex.div_im, ← sub_div,
    div_lt_iff₀ (Complex.normSq_pos.mpr (z_ne ha)),zero_mul]
  unfold z det
  ring_nf

private theorem winding (p a b c : ℝ²) (ha : p ≠ a) (hb : p ≠ b) (hc : p ≠ c) :
    ∃ k : ℤ, turn p a b + turn p b c + turn p c a = 2*k := by
  have H : (((z p b / z p a).arg + (z p c / z p b).arg + (z p a / z p c).arg : ℝ) : Angle) = 0 := by
    simp only [Angle.coe_add,Complex.arg_div_coe_angle (z_ne hb) (z_ne ha),
      Complex.arg_div_coe_angle (z_ne hc) (z_ne hb),Complex.arg_div_coe_angle (z_ne ha) (z_ne hc)]
    abel
  obtain ⟨k,hk⟩ := Angle.coe_eq_zero_iff.mp H
  rw [zsmul_eq_mul] at hk
  refine ⟨k,?_⟩
  unfold turn
  field_simp
  linarith only [hk]

private theorem turn_cases {x y z : ℝ} {k : ℤ}
    (hx : 0 < |x| ∧ |x| < 1) (hy : 0 < |y| ∧ |y| < 1) (hz : 0 < |z| ∧ |z| < 1)
    (sum : x+y+z = 2*k) :
    if (x<0 ↔ y<0) then
      (if (y<0 ↔ z<0) then |x|+|y|+|z|=2 else |x|+|y|=|z|)
    else (if (y<0 ↔ z<0) then |y|+|z|=|x| else |z|+|x|=|y|) := by
  have h := abs_lt.mp hx.2
  have j := abs_lt.mp hy.2
  have l := abs_lt.mp hz.2
  have lo : (-2:ℝ) < k := by linarith
  have hi : (k:ℝ) < 2 := by linarith
  have Lo : (-2:ℤ) < k := by exact_mod_cast lo
  have Hi : k < (2:ℤ) := by exact_mod_cast hi
  have K : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases lt_or_gt_of_ne (abs_pos.mp hx.1) with X | X <;>
    rcases lt_or_gt_of_ne (abs_pos.mp hy.1) with Y | Y <;>
    rcases lt_or_gt_of_ne (abs_pos.mp hz.1) with Z | Z <;>
    rcases K with rfl | rfl | rfl <;>
    simp [X,Y,Z,X.not_gt,Y.not_gt,Z.not_gt,abs_of_neg,abs_of_pos] <;>
    norm_num at sum <;> linarith [h.1,h.2,j.1,j.2,l.1,l.2]

private theorem turn_range {p a b : ℝ²} (hn : ¬ Collinear ℝ {a,p,b}) :
    0 < |turn p a b| ∧ |turn p a b| < 1 := by
  rw [unsigned p a b (ne₁₂_of_not_collinear hn).symm (ne₂₃_of_not_collinear hn)]
  exact ⟨div_pos (angle_pos_of_not_collinear hn) pi_pos,
    (div_lt_one pi_pos).mpr (angle_lt_pi_of_not_collinear hn)⟩

/-- The pencil angle-addition constraints, for every three rays with common origin. -/
theorem pencil (p a b c : ℝ²)
    (ab : ¬ Collinear ℝ {a,p,b}) (bc : ¬ Collinear ℝ {b,p,c}) (ca : ¬ Collinear ℝ {c,p,a}) :
    let A := angle a p b / π
    let B := angle b p c / π
    let C := angle c p a / π
    if (det p a b < 0 ↔ det p b c < 0) then
      (if (det p b c < 0 ↔ det p c a < 0) then A+B+C=2 else A+B=C)
    else (if (det p b c < 0 ↔ det p c a < 0) then B+C=A else C+A=B) := by
  have A := (ne₁₂_of_not_collinear ab).symm
  have B := (ne₁₂_of_not_collinear bc).symm
  have C := (ne₁₂_of_not_collinear ca).symm
  obtain ⟨k,hs⟩ := winding p a b c A B C
  simpa only [negative p a b A,negative p b c B,negative p c a C,
    unsigned p a b A B,unsigned p b c B C,unsigned p c a C A]
    using turn_cases (turn_range ab) (turn_range bc) (turn_range ca) hs

#print axioms pencil
end Erdos831.PencilGeometry
