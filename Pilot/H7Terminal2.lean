import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
theorem terminal2 (x0 x1 x2 : ℝ) (h0 : 0 < x0) (h1 : 0 < x1) (h2 : 0 < x2)
(hz : -x0^76 + 2*x0^66*x1^8 - 2*x0^46*x1^24 + x0^36*x1^32 = 0)
(hp1 : 0 < -x0^32 + x0^22*x1^8)
 : False := by
  have n0 : x0 ≠ 0 := ne_of_gt (by positivity)
  have n1 : x0^5 - x1^4 ≠ 0 := by
    intro hf
    have he : -x0^32 + x0^22*x1^8 = (x0^5 - x1^4) * (-x0^27 - x0^22*x1^4) := by ring
    rw [hf, zero_mul] at he
    exact (ne_of_gt hp1) he
  have n2 : x0^5 + x1^4 ≠ 0 := ne_of_gt (by positivity)
  have n3 : x0^10 + x1^8 ≠ 0 := ne_of_gt (by positivity)
  have he : (-1 : ℝ) * (x0)^36 * (x0^5 - x1^4)^3 * (x0^5 + x1^4)^3 * (x0^10 + x1^8)^1 = 0 := by calc
    _ = -x0^76 + 2*x0^66*x1^8 - 2*x0^46*x1^24 + x0^36*x1^32 := by ring
    _ = 0 := hz
  simpa [n0, n1, n2, n3] using he
#print axioms terminal2
theorem gram2 (x0 x1 x2 : ℝ) (h0 : 0 < x0) (h1 : 0 < x1) (h2 : 0 < x2)
(rankTwo : (((1) / (1)) * ((x0^22) / (x1^12)) * ((x0^14) / (1))) -(((1) / (1)) * ((x0^23) / (x1^10)) * ((x0^23) / (x1^10))) -(((x0^16) / (x1^10)) * ((x0^16) / (x1^10)) * ((x0^14) / (1))) +(((x0^16) / (x1^10)) * ((x0^23) / (x1^10)) * ((x0^27) / (x1^16))) +(((x0^27) / (x1^16)) * ((x0^16) / (x1^10)) * ((x0^23) / (x1^10))) -(((x0^27) / (x1^16)) * ((x0^22) / (x1^12)) * ((x0^27) / (x1^16))) = 0) (principalPos : 0 < ((1) / (1)) * ((x0^22) / (x1^12)) - ((x0^16) / (x1^10))^2) : False := by
  apply terminal2 x0 x1 x2 h0 h1 h2
  · have e : -x0^76 + 2*x0^66*x1^8 - 2*x0^46*x1^24 + x0^36*x1^32 = ((((1) / (1)) * ((x0^22) / (x1^12)) * ((x0^14) / (1))) -(((1) / (1)) * ((x0^23) / (x1^10)) * ((x0^23) / (x1^10))) -(((x0^16) / (x1^10)) * ((x0^16) / (x1^10)) * ((x0^14) / (1))) +(((x0^16) / (x1^10)) * ((x0^23) / (x1^10)) * ((x0^27) / (x1^16))) +(((x0^27) / (x1^16)) * ((x0^16) / (x1^10)) * ((x0^23) / (x1^10))) -(((x0^27) / (x1^16)) * ((x0^22) / (x1^12)) * ((x0^27) / (x1^16)))) * (x1^44) := by
      field_simp [ne_of_gt h0, ne_of_gt h1, ne_of_gt h2] <;> ring
    simpa only [rankTwo, zero_mul] using e
  · have e : -x0^32 + x0^22*x1^8 = (((1) / (1)) * ((x0^22) / (x1^12)) - ((x0^16) / (x1^10))^2) * (x1^20) := by
      field_simp [ne_of_gt h0, ne_of_gt h1, ne_of_gt h2] <;> ring
    rw [e]
    exact mul_pos principalPos (by positivity)
#print axioms gram2
