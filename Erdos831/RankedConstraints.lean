module

public import Erdos831.RankedPlane

@[expose] public section

open EuclideanGeometry Real
open scoped Classical
namespace Erdos831.RankedPlane.Frame
variable (F : Frame)

theorem d_symm (i j : Fin 5) : F.d i j = F.d j i := by
  simp only [d,edgeSq_eq,dist_comm (F.p i) (F.p j)]

theorem alpha_symm (i j : Fin 5) (c : Fin 4) : F.alpha i j c = F.alpha j i c := by
  unfold alpha; rw [dist_comm]

theorem theta_symm (i j k : Fin 5) : F.theta i j k = F.theta i k j := by
  unfold theta; rw [angle_comm]

theorem accessible {i j k : Fin 5} {c : Fin 4} (h : F.Hits i j k c) :
    dist (F.p i) (F.p j) ∈ Set.Icc 0 (2*F.R c) := by
  obtain ⟨s,a,b,_,hr⟩ := h
  have A : dist (F.p i) s.center = s.radius := a
  have B : dist (F.p j) s.center = s.radius := b
  have H := dist_triangle (F.p i) s.center (F.p j)
  rw [dist_comm s.center (F.p j),A,B,hr] at H
  exact ⟨dist_nonneg,by linarith⟩

theorem alpha_range {i j : Fin 5} (ij : i ≠ j) (c : Fin 4) :
    0 < F.alpha i j c ∧ F.alpha i j c ≤ 1/2 :=
  ArcGeometry.range (dist_pos.mpr (F.p.injective.ne ij)) (mul_pos (by norm_num) (F.pos c))

theorem rank_angle_order {i j k : Fin 5} {c e : Fin 4} (ij : i ≠ j) (he : c < e)
    (h : F.Hits i j k c) : F.alpha i j e < F.alpha i j c :=
  ArcGeometry.diameter_order (dist_pos.mpr (F.p.injective.ne ij)) (F.accessible h).2
    (by linarith only [F.R.strictMono he])

private theorem dist_d_order (i j a b : Fin 5) :
    (dist (F.p i) (F.p j) < dist (F.p a) (F.p b) ↔ F.d i j < F.d a b) ∧
    (dist (F.p i) (F.p j) = dist (F.p a) (F.p b) ↔ F.d i j = F.d a b) := by
  simp only [d,edgeSq_eq,dist_comm (F.p j) (F.p i),dist_comm (F.p b) (F.p a),
    div_lt_div_iff_of_pos_right F.scale_pos,div_left_inj' F.scale_pos.ne',
    sq_lt_sq₀ dist_nonneg dist_nonneg,sq_eq_sq₀ dist_nonneg dist_nonneg,and_self]

theorem same_radius_order {i j k a b t : Fin 5} {c : Fin 4}
    (h : F.Hits i j k c) (H : F.Hits a b t c) :
    (F.alpha i j c < F.alpha a b c ↔ F.d i j < F.d a b) ∧
    (F.alpha i j c = F.alpha a b c ↔ F.d i j = F.d a b) := by
  have m := ArcGeometry.chord_order (show 0 < 2*F.R c by linarith only [F.pos c])
  have h₁ := F.accessible h
  have h₂ := F.accessible H
  exact ⟨(m.lt_iff_lt h₁ h₂).trans (F.dist_d_order ..).1,
    (m.eq_iff_eq h₁ h₂).trans (F.dist_d_order ..).2⟩

theorem crossed_order {i j k a b t : Fin 5} {c e : Fin 4} (ce : c < e)
    (h : F.Hits i j k c) (H : F.Hits a b t c) :
    (F.alpha i j c - F.alpha i j e < F.alpha a b c - F.alpha a b e ↔ F.d i j < F.d a b) ∧
    (F.alpha i j c - F.alpha i j e = F.alpha a b c - F.alpha a b e ↔ F.d i j = F.d a b) := by
  have m := ArcGeometry.difference_order (D := 2*F.R c) (E := 2*F.R e)
    (by linarith only [F.pos c]) (by linarith only [F.R.strictMono ce])
  have h₁ := F.accessible h
  have h₂ := F.accessible H
  exact ⟨(m.lt_iff_lt h₁ h₂).trans (F.dist_d_order ..).1,
    (m.eq_iff_eq h₁ h₂).trans (F.dist_d_order ..).2⟩

private theorem scaled_q (i j k : Fin 5) : F.d i k + F.d j k - F.d i j =
    OrderGeometry.q (F.p i) (F.p j) (F.p k) / F.scale := by
  unfold d OrderGeometry.q; rw [sub_div,add_div]

theorem opposite {i j k : Fin 5} {c : Fin 4} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (h : F.Hits i j k c) :
    F.theta k i j = if F.d i k + F.d j k - F.d i j ≥ 0 then
      F.alpha i j c else 1-F.alpha i j c := by
  have nc := F.noncol ik jk.symm ij
  let T : Affine.Triangle ℝ ℝ² := ⟨![F.p i,F.p k,F.p j],affineIndependent_iff_not_collinear_set.mpr nc⟩
  obtain ⟨s,a,b,d,hr⟩ := h
  have eq : s = T.circumsphere := by
    by_contra hn
    rcases eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two (by simp : Module.finrank ℝ ℝ² = 2)
      hn (F.p.injective.ne ij) a b d (T.mem_circumsphere 0) (T.mem_circumsphere 2) (T.mem_circumsphere 1)
      with H | H
    · exact F.p.injective.ne ik.symm H
    · exact F.p.injective.ne jk.symm H
  have R : T.circumradius = F.R c := by rw [eq] at hr; exact hr
  have A := ArcGeometry.opposite_angle (F.p i) (F.p j) (F.p k) nc
  change F.theta k i j = if OrderGeometry.q _ _ _ ≥ 0 then
    ArcGeometry.arc (2*T.circumradius) _ else 1-ArcGeometry.arc (2*T.circumradius) _ at A
  rw [R] at A
  simpa only [F.scaled_q,le_div_iff₀ F.scale_pos,zero_mul,alpha] using A

/-- One common sign reversal normalizes the orientation of vertices 0,1,2. -/
def polarity := 0 < det (F.p 0) (F.p 1) (F.p 2)
def ccw (i j k : Fin 5) := F.polarity ↔ 0 < det (F.p i) (F.p j) (F.p k)
def o (i j k l : Option (Fin 5)) :=
  F.polarity ↔ 0 < LiftSigns.orient (i.map F.p) (j.map F.p) (k.map F.p) (l.map F.p)

theorem ccw012 : F.ccw 0 1 2 := Iff.rfl

theorem incircle {i j k l : Fin 5} {u v : Fin 4} (ij : i≠j) (ik : i≠k) (il : i≠l)
    (jk : j≠k) (jl : j≠l) (kl : k≠l) (hu : F.Hits i j k u) (hv : F.Hits i j l v) (vu : v ≤ u) :
    F.d i k + F.d j k - F.d i j ≠ 0 ∧
      (0 < F.d i k + F.d j k - F.d i j ↔ (F.o i j k l ↔ F.ccw i j l)) := by
  obtain ⟨s,A,B,C,S⟩ := hu
  obtain ⟨t,A',B',D,T⟩ := hv
  have H := OrderGeometry.incircle_sign (F.p.injective.ne ij) A B C A' B' D
    (F.noncyc ij ik il jk jl kl) (F.noncol ij jk ik) (F.noncol ij jl il)
    (show t.radius^2 ≤ s.radius^2 by rw [S,T]; exact (sq_le_sq₀ (F.pos v).le (F.pos u).le).mpr (F.R.monotone vu))
  rw [F.scaled_q,div_pos_iff_of_pos_right F.scale_pos]
  refine ⟨div_ne_zero H.1 F.scale_pos.ne',?_⟩
  simp only [o,ccw,Option.map_some,LiftSigns.finite_bracket]
  tauto

theorem pencil {i j k l : Fin 5} (ij : i≠j) (ik : i≠k) (il : i≠l)
    (jk : j≠k) (jl : j≠l) (kl : k≠l) :
    if (F.ccw i j k ↔ F.ccw i k l) then
      (if (F.ccw i k l ↔ F.ccw i l j) then F.theta i j k+F.theta i k l+F.theta i l j=2
       else F.theta i j k+F.theta i k l=F.theta i l j)
    else (if (F.ccw i k l ↔ F.ccw i l j) then F.theta i k l+F.theta i l j=F.theta i j k
       else F.theta i l j+F.theta i j k=F.theta i k l) := by
  classical
  have n₁ := F.noncol ij jk ik
  have n₂ := F.noncol ik kl il
  have n₃ := F.noncol il jl.symm ij
  have h := PencilGeometry.pencil (F.p i) (F.p j) (F.p k) (F.p l)
    (F.noncol ij.symm ik jk) (F.noncol ik.symm il kl) (F.noncol il.symm ij jl.symm)
  have H (a b : ℝ) (ha : a≠0) (hb : b≠0) :
      ((F.polarity ↔ 0<a) ↔ (F.polarity ↔ 0<b)) ↔ (a<0 ↔ b<0) := by
    rcases lt_or_gt_of_ne ha with A | A <;> rcases lt_or_gt_of_ne hb with B | B <;>
      by_cases p : F.polarity <;> simp [A,A.not_gt,B,B.not_gt,p]
  unfold ccw theta
  simp only [H _ _ (det_ne_of_not_collinear n₁) (det_ne_of_not_collinear n₂),
      H _ _ (det_ne_of_not_collinear n₂) (det_ne_of_not_collinear n₃)]
  exact h

#print axioms crossed_order
#print axioms opposite
#print axioms incircle
#print axioms pencil
end Erdos831.RankedPlane.Frame
