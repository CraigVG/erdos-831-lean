module

public import Erdos831.Witness

@[expose] public section

namespace Erdos831.Hyperbola
open EuclideanGeometry

noncomputable def point (K t : ℝ) : ℝ² := WithLp.toLp 2 ![t,K/t]

theorem det_eq (K : ℝ) {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    det (point K a) (point K b) (point K c) = K*(b-a)*(c-a)*(c-b)/(a*b*c) := by
  change (b-a)*(K/c-K/a)-(K/b-K/a)*(c-a) = _
  field_simp
  ring

theorem edge_eq (K : ℝ) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    edgeSq (point K a) (point K b) = (b-a)^2*(a^2*b^2+K^2)/(a*b)^2 := by
  change (b-a)^2+(K/b-K/a)^2 = _
  field_simp
  ring

def circleExpr (p q r s : ℝ²) := edgeSq p q * det p r s - edgeSq p r * det p q s + edgeSq p s * det p q r

theorem circle_eq (K : ℝ) {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    circleExpr (point K a) (point K b) (point K c) (point K d) =
    K*(b-a)*(c-a)*(d-a)*(c-b)*(d-b)*(d-c)*(a*b*c*d-K^2)/(a*b*c*d)^2 := by
  rw [circleExpr,edge_eq _ ha hb,edge_eq _ ha hc,edge_eq _ ha hd,
    det_eq _ ha hc hd,det_eq _ ha hb hd,det_eq _ ha hb hc]
  field_simp
  ring

def radiusNum (B a b c : ℝ) := (a*b+B)*(a*c+B)*(b*c+B)
def radiusDen (B a b c : ℝ) := 4*B*a*b*c

theorem radius_eq {K a b c q : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : radiusDen (K^2) (a^2) (b^2) (c^2) * q = radiusNum (K^2) (a^2) (b^2) (c^2)) :
    4 * det (point K a) (point K b) (point K c)^2*q =
    edgeSq (point K a) (point K b) * edgeSq (point K a) (point K c) * edgeSq (point K b) (point K c) := by
  rw [det_eq _ ha hb hc,edge_eq _ ha hb,edge_eq _ ha hc,edge_eq _ hb hc]
  unfold radiusNum radiusDen at h
  apply (mul_left_cancel₀ (a := (a*b*c)^4) (by positivity))
  calc
    _ = (b-a)^2*(c-a)^2*(c-b)^2 * (4*K^2*a^2*b^2*c^2*q) := by field_simp
    _ = _ := by rw [h]; field_simp
end Erdos831.Hyperbola
