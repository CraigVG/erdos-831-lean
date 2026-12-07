module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Erdos831.Geometry

@[expose] public section

namespace Erdos831.Radical
variable {R : Type*} [CommRing R]
abbrev Ext (d : R) := QuadraticAlgebra R d 0

def val {d : R} (f : R →+* ℝ) (v : ℝ) (hv : v^2 = f d) : Ext d →+* ℝ where
  toFun z := f z.re + f z.im * v
  map_zero' := by simp
  map_one' := by change f 1 + f 0 * v = 1; simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp
    linear_combination -(f x.im)*(f y.im)*hv

def N {d : R} (x : Ext d) : R := x.re^2-d*x.im^2

theorem norm_map {d : R} (f : R →+* ℝ) (v : ℝ) (hv : v^2 = f d) (x : Ext d) :
    f (N x) = val f v hv x * (f x.re - f x.im*v) := by
  simp [N,val]
  linear_combination (f x.im)^2 * hv

theorem nonzero {d : R} {f : R →+* ℝ} {v : ℝ} {hv : v^2 = f d} {x : Ext d}
    (h : f (N x) ≠ 0) : val f v hv x ≠ 0 := by
  rw [norm_map f v hv] at h
  exact left_ne_zero_of_mul h

/-- A sufficient sign test using only signs in the base ring. -/
def positive {d : R} [DecidableEq R] (pos : R → Bool) (z : Ext d) : Bool :=
  (pos z.re && (z.im == 0 || pos z.im || pos (N z))) ||
  (pos z.im && (z.re == 0 || pos z.re || pos (-N z)))

theorem positive_sound {d : R} [DecidableEq R] (f : R →+* ℝ) (v : ℝ)
    (hv : v^2 = f d) (vp : 0 < v) (pos : R → Bool) (hp : ∀ x, pos x → 0 < f x) (z : Ext d)
    (hz : positive pos z) : 0 < val f v hv z := by
  have hn := norm_map f v hv z
  change f (N z) = (f z.re + f z.im*v)*(f z.re-f z.im*v) at hn
  change 0 < f z.re + f z.im*v
  simp only [positive,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hz
  rcases hz with ⟨a,(b|b)|b⟩ | ⟨b,(a|a)|a⟩
  · simpa [b] using hp _ a
  · exact add_pos (hp _ a) (mul_pos (hp _ b) vp)
  · have A := hp _ a
    have B := hp _ b
    by_contra! h
    have hc : 0 ≤ f z.re - f z.im*v := by linarith
    linarith [mul_nonpos_of_nonpos_of_nonneg h hc]
  · simpa [a] using mul_pos (hp _ b) vp
  · exact add_pos (hp _ a) (mul_pos (hp _ b) vp)
  · have A := hp _ a
    rw [map_neg] at A
    have B := mul_pos (hp _ b) vp
    by_contra! h
    have hc : f z.re - f z.im*v ≤ 0 := by linarith
    linarith [mul_nonneg_of_nonpos_of_nonpos h hc]

end Erdos831.Radical
