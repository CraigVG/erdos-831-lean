module

public import Erdos831.Determinants

@[expose] public section

open EuclideanGeometry
namespace Erdos831.OrderGeometry

/-- Twice the inner product of the two sides incident with the opposite vertex. -/
def q (a b c : ℝ²) := edgeSq a c + edgeSq b c - edgeSq a b

private theorem gram (a b c : ℝ²) :
    4 * edgeSq a c * edgeSq b c = q a b c ^ 2 + 4 * det a b c ^ 2 := by
  unfold edgeSq q det
  unfold edgeSq
  ring

/-- Equal-distance incidence realizes the chord-length and radius variables. -/
theorem chord_identity {s : Sphere ℝ²} {a b c : ℝ²} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    edgeSq a b * (q a b c ^ 2 + 4 * det a b c ^ 2) = 16 * det a b c ^ 2 * s.radius ^ 2 := by
  rw [← gram]
  linear_combination -4 * radius_identity ha hb hc

theorem chord_bound {s : Sphere ℝ²} {a b : ℝ²} (ha : a ∈ s) (hb : b ∈ s) :
    edgeSq a b ≤ 4 * s.radius ^ 2 := by
  have h := dist_triangle b s.center a
  rw [dist_comm s.center a] at h
  change dist a s.center = s.radius at ha
  change dist b s.center = s.radius at hb
  rw [ha,hb] at h
  rw [edgeSq_eq]
  nlinarith [sq_le_sq₀ (dist_nonneg : 0 ≤ dist b a) (by linarith [dist_nonneg (x:=a) (y:=s.center)]) |>.2 h]

private theorem sign_of_sq_order {x y : ℝ} (h : y^2 ≤ x^2) (hne : x ≠ y) :
    x ≠ 0 ∧ (0 < x-y ↔ 0 < x) := by
  have habs : |y| ≤ |x| := (sq_le_sq).mp h
  constructor
  · rintro rfl
    simp at habs
    exact hne habs.symm
  · constructor
    · intro hp
      by_contra! hn
      rw [abs_of_nonpos hn] at habs
      have := neg_abs_le y
      linarith
    · intro hp
      rw [abs_of_pos hp] at habs
      exact sub_pos.mpr (lt_of_le_of_ne ((le_abs_self _).trans habs) hne.symm)

/-- The sign comparison emitted by signs.py for two triangles on the same chord.
In the row order (x,y,x²+y²,1), the lifted determinant equals minus incircle. -/
theorem incircle_sign {a b c d : ℝ²} {s t : Sphere ℝ²} (ab : a ≠ b)
    (as_ : a ∈ s) (bs : b ∈ s) (cs : c ∈ s)
    (at_ : a ∈ t) (bt : b ∈ t) (dt : d ∈ t)
    (hs : ¬ Cospherical {a,b,c,d}) (nc : ¬ Collinear ℝ {a,b,c})
    (nd : ¬ Collinear ℝ {a,b,d}) (order : t.radius^2 ≤ s.radius^2) :
    q a b c ≠ 0 ∧ (0 < q a b c ↔ ((0 < -incircle a b c d) ↔ 0 < det a b d)) := by
  have E : 0 < edgeSq a b := by rw [edgeSq_eq]; exact sq_pos_of_pos (dist_pos.mpr ab.symm)
  have hc := chord_identity as_ bs cs
  have hd := chord_identity at_ bt dt
  have hid : det a b d * q a b c - det a b c * q a b d = -2 * incircle a b c d := by
    unfold q incircle edgeSq det
    ring
  have hsquare : (det a b c * q a b d)^2 ≤ (det a b d * q a b c)^2 := by
    apply (le_of_mul_le_mul_left · E)
    nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg (det a b c)) (sq_nonneg (det a b d)))
      (sub_nonneg.mpr order), congrArg (fun v : ℝ => v * det a b d ^ 2) hc,
      congrArg (fun v : ℝ => v * det a b c ^ 2) hd]
  have different : det a b d * q a b c ≠ det a b c * q a b d := by
    intro eq
    exact incircle_ne nc hs (by linarith)
  obtain ⟨prodne, sign⟩ := sign_of_sq_order hsquare different
  have hq : q a b c ≠ 0 := right_ne_zero_of_mul prodne
  refine ⟨hq, ?_⟩
  have lift : 0 < -incircle a b c d ↔ 0 < det a b d * q a b c := by
    rw [← sign]; constructor <;> intro h <;> linarith
  rw [lift]
  rcases lt_or_gt_of_ne (det_ne_of_not_collinear nd) with H | H <;>
    rcases lt_or_gt_of_ne hq with Q | Q <;>
    simp [H.not_gt, H, Q.not_gt, Q, mul_pos_iff]

#print axioms incircle_sign
end Erdos831.OrderGeometry
