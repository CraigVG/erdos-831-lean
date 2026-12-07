module

public import Erdos831.OrderGeometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Geometry.Euclidean.Angle.Sphere

@[expose] public section

open EuclideanGeometry Real
namespace Erdos831.ArcGeometry

/-- Minor inscribed angle in units of π, parametrized by the diameter. -/
noncomputable def arc (D x : ℝ) := arcsin (x / D) / π

theorem range {D x : ℝ} (hx : 0 < x) (hD : 0 < D) : 0 < arc D x ∧ arc D x ≤ 1/2 := by
  unfold arc
  exact ⟨div_pos (arcsin_pos.mpr (div_pos hx hD)) pi_pos,
    (div_le_iff₀ pi_pos).mpr (by linarith [arcsin_le_pi_div_two (x/D)])⟩

theorem chord_order {D : ℝ} (hp : 0 < D) : StrictMonoOn (arc D) (Set.Icc 0 D) := by
  intro x hx y hy h
  apply (div_lt_div_iff_of_pos_right pi_pos).mpr
  apply arcsin_lt_arcsin
  · linarith [div_nonneg hx.1 hp.le]
  · exact (div_lt_div_iff_of_pos_right hp).mpr h
  · exact (div_le_one hp).mpr hy.2

theorem diameter_order {D E x : ℝ} (hx : 0 < x) (hxD : x ≤ D) (hDE : D < E) :
    arc E x < arc D x := by
  have hd := hx.trans_le hxD
  apply (div_lt_div_iff_of_pos_right pi_pos).mpr
  apply arcsin_lt_arcsin
  · linarith [div_pos hx (hd.trans hDE)]
  · exact div_lt_div_of_pos_left hx hd hDE
  · exact (div_le_one hd).mpr hxD

private theorem deriv_arc {D x : ℝ} (hx : 0 < x) (hxD : x < D) :
    HasDerivAt (arc D) (1 / √(D^2-x^2) / π) x := by
  have hd := hx.trans hxD
  have hpos := div_pos hx hd
  have hlt := (div_lt_one hd).mpr hxD
  have der := ((hasDerivAt_arcsin (show x/D ≠ -1 by linarith) hlt.ne).comp x
    ((hasDerivAt_id x).div_const D)).div_const π
  have hrad : 0 < D^2-x^2 := sub_pos.mpr ((sq_lt_sq₀ hx.le hd.le).mpr hxD)
  have hsqr : √(1-(x/D)^2) = √(D^2-x^2)/D := by
    rw [show 1-(x/D)^2 = (D^2-x^2)/D^2 by field_simp,
      Real.sqrt_div hrad.le, Real.sqrt_sq hd.le]
  have eq : 1 / √(D^2-x^2) / π = (1 / √(1-(x/D)^2) * (1/D)) / π := by
    rw [hsqr]; field_simp
  rw [eq]; exact der

/-- The diameter-difference test in angles.py, including the endpoint at the
smaller diameter. Continuity handles that endpoint without differentiating there. -/
theorem difference_order {D E : ℝ} (hd : 0 < D) (hDE : D < E) :
    StrictMonoOn (fun x => arc D x - arc E x) (Set.Icc 0 D) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 D)
  · unfold arc
    fun_prop
  · intro x h
    rw [interior_Icc] at h
    have dx := deriv_arc h.1 h.2
    have ex := deriv_arc h.1 (h.2.trans hDE)
    change 0 < deriv (arc D - arc E) x
    rw [(dx.sub ex).deriv]
    apply sub_pos.mpr
    apply (div_lt_div_iff_of_pos_right pi_pos).mpr
    apply one_div_lt_one_div_of_lt
    · exact Real.sqrt_pos_of_pos (sub_pos.mpr ((sq_lt_sq₀ h.1.le hd.le).mpr h.2))
    · apply Real.sqrt_lt_sqrt (sub_nonneg.mpr ((sq_le_sq₀ h.1.le hd.le).mpr h.2.le))
      exact sub_lt_sub_right ((sq_lt_sq₀ hd.le (hd.trans hDE).le).mpr hDE) _

/-- The solver's branch for the opposite angle is fixed by the sign of q.
The circumradius is the canonical radius of this geometric triple. -/
theorem opposite_angle (a b c : ℝ²) (nc : ¬ Collinear ℝ {a,c,b}) :
    let t : Affine.Triangle ℝ ℝ² := ⟨![a,c,b],affineIndependent_iff_not_collinear_set.mpr nc⟩
    angle a c b / π = if 0 ≤ OrderGeometry.q a b c then
      arc (2*t.circumradius) (dist a b) else 1 - arc (2*t.circumradius) (dist a b) := by
  intro t
  have hs := t.dist_div_sin_angle_eq_two_mul_circumradius
    (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
  change dist a b / sin (angle a c b) = 2 * t.circumradius at hs
  have ha := angle_pos_of_not_collinear nc
  have hb := angle_lt_pi_of_not_collinear nc
  have hn := sin_pos_of_not_collinear nc
  have hab : a ≠ b := ne₁₃_of_not_collinear nc
  have hp : 0 < 2*t.circumradius := hs ▸ div_pos (dist_pos.mpr hab) hn
  have frac : dist a b / (2*t.circumradius) = sin (angle a c b) := by
    apply (div_eq_iff hp.ne').mpr
    linarith [(div_eq_iff hn.ne').mp hs]
  have hq : OrderGeometry.q a b c = (2 * dist a c * dist b c) * cos (angle a c b) := by
    unfold OrderGeometry.q
    rw [edgeSq_eq,edgeSq_eq,edgeSq_eq,dist_comm c a,dist_comm c b,dist_comm b a]
    nlinarith only [law_cos a c b]
  have side : 0 < 2*dist a c*dist b c :=
    mul_pos (mul_pos (by norm_num) (dist_pos.mpr (ne₁₂_of_not_collinear nc)))
      (dist_pos.mpr (ne₂₃_of_not_collinear nc).symm)
  have criterion : 0 ≤ OrderGeometry.q a b c ↔ angle a c b ≤ π/2 := by
    rw [hq,mul_nonneg_iff_of_pos_left side]
    constructor
    · intro h
      by_contra! H
      have hl := cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ π/2 by positivity) hb.le H
      rw [cos_pi_div_two] at hl
      linarith
    · exact fun h => cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) h
  unfold arc
  rw [frac]
  split_ifs with h
  · rw [arcsin_sin (by linarith [pi_pos]) (criterion.mp h)]
  · have H : π/2 < angle a c b := lt_of_not_ge (fun hh => h (criterion.mpr hh))
    rw [← sin_pi_sub (angle a c b), arcsin_sin (by linarith [pi_pos]) (by linarith)]
    field_simp; ring

theorem triangle_sum (a b c : ℝ²) (ab : b ≠ a) :
    angle a b c / π + angle b c a / π + angle c a b / π = 1 := by
  have h := angle_add_angle_add_angle_eq_pi c ab
  field_simp
  linarith [h]

#print axioms opposite_angle
#print axioms difference_order
end Erdos831.ArcGeometry
