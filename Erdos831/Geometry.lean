module

public import Erdos831
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

open EuclideanGeometry
namespace Erdos831

def det (a b c : ℝ²) : ℝ :=
  (b 0-a 0)*(c 1-a 1) - (b 1-a 1)*(c 0-a 0)

theorem det_of_collinear (a b c : ℝ²) (h : Collinear ℝ {a,b,c}) : det a b c = 0 := by
  obtain ⟨o,v,hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h
  obtain ⟨i,hi⟩ := hv a (by simp)
  obtain ⟨j,hj⟩ := hv b (by simp)
  obtain ⟨k,hk⟩ := hv c (by simp)
  rw [hi,hj,hk]
  change ((j * v 0 + o 0) - (i * v 0 + o 0)) * ((k * v 1 + o 1) - (i * v 1 + o 1)) -
    ((j * v 1 + o 1) - (i * v 1 + o 1)) * ((k * v 0 + o 0) - (i * v 0 + o 0)) = 0
  ring

def edgeSq (a b : ℝ²) : ℝ := (b 0-a 0)^2 + (b 1-a 1)^2

theorem edgeSq_eq (a b : ℝ²) : edgeSq a b = dist b a ^ 2 := by
  simp [edgeSq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

theorem circleDet_of_sphere {a b c d o : ℝ²} {r : ℝ}
    (ha : dist a o = r) (hb : dist b o = r) (hc : dist c o = r) (hd : dist d o = r) :
    edgeSq a b * det a c d - edgeSq a c * det a b d + edgeSq a d * det a b c = 0 := by
  have eqn (p : ℝ²) (hp : dist p o = r) : edgeSq o p = r^2 := by rw [edgeSq_eq, hp]
  have A := eqn a ha
  have B := eqn b hb
  have C := eqn c hc
  have D := eqn d hd
  unfold edgeSq at *
  unfold det
  linear_combination
    ((c 0-a 0)*(d 1-a 1)-(c 1-a 1)*(d 0-a 0)) * (B-A) -
    ((b 0-a 0)*(d 1-a 1)-(b 1-a 1)*(d 0-a 0)) * (C-A) +
    ((b 0-a 0)*(c 1-a 1)-(b 1-a 1)*(c 0-a 0)) * (D-A)

/-- The polynomial radius identity, valid even before dividing by the triangle determinant. -/
theorem radius_identity {a b c o : ℝ²} {r : ℝ}
    (ha : dist a o = r) (hb : dist b o = r) (hc : dist c o = r) :
    4 * det a b c ^ 2 * r ^ 2 = edgeSq a b * edgeSq a c * edgeSq b c := by
  let u := b 0 - a 0
  let v := b 1 - a 1
  let w := c 0 - a 0
  let z := c 1 - a 1
  let x := o 0 - a 0
  let y := o 1 - a 1
  have eqn (p : ℝ²) (hp : dist p o = r) : edgeSq o p = r^2 := by rw [edgeSq_eq, hp]
  have A := eqn a ha
  have B := eqn b hb
  have C := eqn c hc
  unfold edgeSq at A B C
  have h₁ : 2*(u*x+v*y) = u^2+v^2 := by dsimp [u,v,x,y]; linear_combination A-B
  have h₂ : 2*(w*x+z*y) = w^2+z^2 := by dsimp [w,z,x,y]; linear_combination A-C
  have hx : 2*(u*z-v*w)*x = z*(u^2+v^2)-v*(w^2+z^2) := by linear_combination z*h₁-v*h₂
  have hy : 2*(u*z-v*w)*y = u*(w^2+z^2)-w*(u^2+v^2) := by linear_combination u*h₂-w*h₁
  have hr : r^2 = x^2+y^2 := by dsimp [x,y]; linear_combination -A
  have hbc : edgeSq b c = (w-u)^2+(z-v)^2 := by dsimp [edgeSq,w,u,z,v]; ring
  rw [hbc, hr]
  change 4*(u*z-v*w)^2*(x^2+y^2) = (u^2+v^2)*(w^2+z^2)*_
  calc
    _ = (2*(u*z-v*w)*x)^2 + (2*(u*z-v*w)*y)^2 := by ring
    _ = _ := by rw [hx,hy]; ring

end Erdos831
