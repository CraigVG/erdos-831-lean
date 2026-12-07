module

public import Erdos831.OrderGeometry

@[expose] public section

open EuclideanGeometry
namespace Erdos831.LiftSigns

/-- A finite point is lifted to the paraboloid. The vertical point is at infinity. -/
def lift : Option ℝ² → Fin 4 → ℝ
  | some p => ![p 0, p 1, (p 0)^2 + (p 1)^2, 1]
  | none => ![0, 0, 1, 0]

def minor (a b c : Fin 4 → ℝ) (i j k : Fin 4) :=
  a i * (b j * c k - b k * c j) - a j * (b i * c k - b k * c i) +
    a k * (b i * c j - b j * c i)

def bracket (a b c d : Fin 4 → ℝ) :=
  a 0 * minor b c d 1 2 3 - a 1 * minor b c d 0 2 3 +
    a 2 * minor b c d 0 1 3 - a 3 * minor b c d 0 1 2

def orient (a b c d : Option ℝ²) := bracket (lift a) (lift b) (lift c) (lift d)

theorem finite_bracket (a b c d : ℝ²) :
    orient (some a) (some b) (some c) (some d) = -incircle a b c d := by
  simp [orient, bracket, minor, lift, incircle, det, edgeSq]; ring

theorem infinity_bracket (a b c : ℝ²) :
    orient (some a) (some b) (some c) none = -det a b c := by
  simp [orient, bracket, minor, lift, det]; ring

theorem swap_first (a b c d : Fin 4 → ℝ) : bracket b a c d = -bracket a b c d := by
  unfold bracket minor; ring

theorem swap_middle (a b c d : Fin 4 → ℝ) : bracket a c b d = -bracket a b c d := by
  unfold bracket minor; ring

theorem swap_last (a b c d : Fin 4 → ℝ) : bracket a b d c = -bracket a b c d := by
  unfold bracket minor; ring

private theorem cofactor (a b c d e : Fin 4 → ℝ) (i : Fin 4) :
    bracket b c d e * a i - bracket a c d e * b i + bracket a b d e * c i -
      bracket a b c e * d i + bracket a b c d * e i = 0 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  rcases h with rfl | rfl | rfl | rfl <;> unfold bracket minor <;> ring

/-- This supporting linear form vanishes at the selected lift and is strictly
positive at every other lift, including the point at infinity. -/
def support : Option ℝ² → (Fin 4 → ℝ) → ℝ
  | none, v => v 3
  | some p, v => v 2 - 2 * p 0 * v 0 - 2 * p 1 * v 1 + ((p 0)^2 + (p 1)^2) * v 3

theorem support_self (p : Option ℝ²) : support p (lift p) = 0 := by
  cases p <;> simp [support,lift] <;> ring

theorem support_pos {p q : Option ℝ²} (hne : p ≠ q) : 0 < support p (lift q) := by
  cases p with
  | none => cases q <;> simp_all [support,lift]
  | some a =>
    cases q with
    | none => simp [support,lift]
    | some b =>
      have h : a ≠ b := by simpa using hne
      have e : support (some a) (lift (some b)) = edgeSq a b := by
        simp [support,lift,edgeSq]; ring
      rw [e,edgeSq_eq]; exact sq_pos_of_pos (dist_pos.mpr h.symm)

theorem circuit_balance (p a b c d e : Option ℝ²) :
    orient b c d e * support p (lift a) - orient a c d e * support p (lift b) +
    orient a b d e * support p (lift c) - orient a b c e * support p (lift d) +
    orient a b c d * support p (lift e) = 0 := by
  have h := cofactor (lift a) (lift b) (lift c) (lift d) (lift e)
  unfold orient
  cases p with
  | none => exact h 3
  | some p =>
    simp only [support]
    linear_combination h 2 - 2*(p 0)*h 0 - 2*(p 1)*h 1 + ((p 0)^2+(p 1)^2)*h 3

/-- Of the four circuit coefficients left after omitting a chosen point, at
least one is positive and at least one is negative, as required by signs.py. -/
theorem circuit_split (a b c d e : Option ℝ²)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (nz : orient a c d e ≠ 0) :
    (0 < -orient a c d e ∨ 0 < orient a b d e ∨ 0 < -orient a b c e ∨ 0 < orient a b c d) ∧
    (-orient a c d e < 0 ∨ orient a b d e < 0 ∨ -orient a b c e < 0 ∨ orient a b c d < 0) := by
  have h := circuit_balance a a b c d e
  rw [support_self,mul_zero,zero_sub] at h
  have B := support_pos ab
  have C := support_pos ac
  have D := support_pos ad
  have E := support_pos ae
  constructor
  · by_contra! hn
    obtain ⟨hb,hc,hd,he⟩ := hn
    have hnz : 0 < orient a c d e := lt_of_le_of_ne (by linarith) nz.symm
    nlinarith only [h,mul_pos hnz B,mul_nonpos_of_nonpos_of_nonneg hc C.le,
      mul_nonneg (show 0 ≤ orient a b c e by linarith) D.le, mul_nonpos_of_nonpos_of_nonneg he E.le]
  · by_contra! hn
    obtain ⟨hb,hc,hd,he⟩ := hn
    have hnz : orient a c d e < 0 := lt_of_le_of_ne (by linarith) nz
    nlinarith only [h,mul_neg_of_neg_of_pos hnz B,mul_nonneg hc C.le,
      mul_nonpos_of_nonpos_of_nonneg (show orient a b c e ≤ 0 by linarith) D.le, mul_nonneg he E.le]

set_option maxHeartbeats 4000000 in
theorem plucker (a b c d e f : Fin 4 → ℝ) :
    bracket a b c d * bracket a b e f - bracket a b c e * bracket a b d f +
      bracket a b c f * bracket a b d e = 0 := by
  unfold bracket minor; ring

#print axioms circuit_split
#print axioms plucker
end Erdos831.LiftSigns
