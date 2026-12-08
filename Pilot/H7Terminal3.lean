import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
theorem terminal3 (x0 x1 x2 : ℝ) (h0 : 0 < x0) (h1 : 0 < x1) (h2 : 0 < x2)
(hz : x0^21*x2^9 - 2*x0^19*x1^4*x2^7 + 2*x0^15*x1^12*x2^3 - x0^13*x1^16*x2 = 0)
(hp2 : 0 < x0^12*x2^4 - x0^10*x1^4*x2^2)
 : False := by
  have n0 : x2 ≠ 0 := ne_of_gt (by positivity)
  have n1 : x0 ≠ 0 := ne_of_gt (by positivity)
  have n2 : x0*x2 - x1^2 ≠ 0 := by
    intro hf
    have he : x0^12*x2^4 - x0^10*x1^4*x2^2 = (x0*x2 - x1^2) * (x0^11*x2^3 + x0^10*x1^2*x2^2) := by ring
    rw [hf, zero_mul] at he
    exact (ne_of_gt hp2) he
  have n3 : x0*x2 + x1^2 ≠ 0 := ne_of_gt (by positivity)
  have n4 : x0^2*x2^2 + x1^4 ≠ 0 := ne_of_gt (by positivity)
  have he : (1 : ℝ) * (x2)^1 * (x0)^13 * (x0*x2 - x1^2)^3 * (x0*x2 + x1^2)^3 * (x0^2*x2^2 + x1^4)^1 = 0 := by calc
    _ = x0^21*x2^9 - 2*x0^19*x1^4*x2^7 + 2*x0^15*x1^12*x2^3 - x0^13*x1^16*x2 := by ring
    _ = 0 := hz
  simpa [n0, n1, n2, n3, n4] using he
#print axioms terminal3
theorem gram3 (x0 x1 x2 : ℝ) (h0 : 0 < x0) (h1 : 0 < x1) (h2 : 0 < x2)
(rankTwo : (((x0^16*x2^8) / (x1^22)) * ((x0^5*x2) / (x1^4)) * ((x1^2) / (1))) -(((x0^16*x2^8) / (x1^22)) * ((x0*x1^2) / (x2)) * ((x0^2) / (1))) -(((x0^9*x2^3) / (x1^10)) * ((x0^10*x2^4) / (x1^12)) * ((x1^2) / (1))) +(((x0^9*x2^3) / (x1^10)) * ((x0*x1^2) / (x2)) * ((x0^5*x2) / (x1^4))) +(((x0^3) / (x2)) * ((x0^10*x2^4) / (x1^12)) * ((x0^2) / (1))) -(((x0^3) / (x2)) * ((x0^5*x2) / (x1^4)) * ((x0^5*x2) / (x1^4))) = 0) (principalPos : 0 < ((x0^10*x2^4) / (x1^12)) * ((x0^2) / (1)) - ((x0^5*x2) / (x1^4))^2) : False := by
  apply terminal3 x0 x1 x2 h0 h1 h2
  · have e : x0^21*x2^9 - 2*x0^19*x1^4*x2^7 + 2*x0^15*x1^12*x2^3 - x0^13*x1^16*x2 = ((((x0^16*x2^8) / (x1^22)) * ((x0^5*x2) / (x1^4)) * ((x1^2) / (1))) -(((x0^16*x2^8) / (x1^22)) * ((x0*x1^2) / (x2)) * ((x0^2) / (1))) -(((x0^9*x2^3) / (x1^10)) * ((x0^10*x2^4) / (x1^12)) * ((x1^2) / (1))) +(((x0^9*x2^3) / (x1^10)) * ((x0*x1^2) / (x2)) * ((x0^5*x2) / (x1^4))) +(((x0^3) / (x2)) * ((x0^10*x2^4) / (x1^12)) * ((x0^2) / (1))) -(((x0^3) / (x2)) * ((x0^5*x2) / (x1^4)) * ((x0^5*x2) / (x1^4)))) * (x1^24) := by
      field_simp [ne_of_gt h0, ne_of_gt h1, ne_of_gt h2] <;> ring
    simpa only [rankTwo, zero_mul] using e
  · have e : x0^12*x2^4 - x0^10*x1^4*x2^2 = (((x0^10*x2^4) / (x1^12)) * ((x0^2) / (1)) - ((x0^5*x2) / (x1^4))^2) * (x1^12) := by
      field_simp [ne_of_gt h0, ne_of_gt h1, ne_of_gt h2] <;> ring
    rw [e]
    exact mul_pos principalPos (by positivity)
#print axioms gram3
