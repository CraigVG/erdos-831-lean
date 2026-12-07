module

public import Erdos831.RankedConstraints

@[expose] public section

open EuclideanGeometry Erdos831.LiftSigns
open scoped Classical
namespace Erdos831.RankedPlane.Frame
variable (F : Frame)
abbrev Vertex := Option (Fin 5)

def raw (a b c d : Vertex) := LiftSigns.orient (a.map F.p) (b.map F.p) (c.map F.p) (d.map F.p)

theorem raw_ne {a b c d : Vertex} (ab : a≠b) (ac : a≠c) (ad : a≠d)
    (bc : b≠c) (bd : b≠d) (cd : c≠d) : F.raw a b c d ≠ 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all only [ne_eq,Option.some.injEq]
  all_goals try contradiction
  case some.some.some.some =>
    rw [raw]; simp only [Option.map_some,finite_bracket,neg_ne_zero]
    exact incircle_ne (F.noncol ab bc ac) (F.noncyc ab ac ad bc bd cd)
  case some.some.some.none =>
    rw [raw]; simp only [Option.map_some,Option.map_none,infinity_bracket,neg_ne_zero]
    exact det_ne_of_not_collinear (F.noncol ab bc ac)
  case some.some.none.some i j k =>
    have eq : F.raw i j none k = det (F.p i) (F.p j) (F.p k) := by
      simp [raw,orient,bracket,minor,lift,det]; ring
    rw [eq]; exact det_ne_of_not_collinear (F.noncol ab bd ad)
  case some.none.some.some i j k =>
    have eq : F.raw i none j k = -det (F.p i) (F.p j) (F.p k) := by
      simp [raw,orient,bracket,minor,lift,det]; ring
    rw [eq]; exact neg_ne_zero.mpr (det_ne_of_not_collinear (F.noncol ac cd ad))
  case none.some.some.some i j k =>
    have eq : F.raw none i j k = det (F.p i) (F.p j) (F.p k) := by
      simp [raw,orient,bracket,minor,lift,det]; ring
    rw [eq]; exact det_ne_of_not_collinear (F.noncol bc cd bd)

private theorem negate_bit (p : Prop) {x : ℝ} (hx : x≠0) :
    (p ↔ 0 < -x) ↔ ¬ (p ↔ 0 < x) := by
  rcases lt_or_gt_of_ne hx with h | h <;> by_cases hp : p <;> simp [hp,h,h.not_gt]

theorem o_swap_first (a b c d : Vertex) (hne : F.raw a b c d ≠ 0) :
    F.o b a c d ↔ ¬ F.o a b c d := by
  unfold o LiftSigns.orient
  rw [swap_first]; exact negate_bit _ hne

theorem o_swap_middle (a b c d : Vertex) (hne : F.raw a b c d ≠ 0) :
    F.o a c b d ↔ ¬ F.o a b c d := by
  unfold o LiftSigns.orient
  rw [swap_middle]; exact negate_bit _ hne

theorem o_swap_last (a b c d : Vertex) (hne : F.raw a b c d ≠ 0) :
    F.o a b d c ↔ ¬ F.o a b c d := by
  unfold o LiftSigns.orient
  rw [swap_last]; exact negate_bit _ hne

theorem at_infinity {i j k : Fin 5} (ij : i≠j) (jk : j≠k) (ik : i≠k) :
    F.ccw i j k ↔ ¬ F.o i j k none := by
  simp only [ccw,o,Option.map_some,Option.map_none,infinity_bracket]
  have h := negate_bit F.polarity (det_ne_of_not_collinear (F.noncol ij jk ik))
  tauto

private theorem sign_product (p : Prop) {x y : ℝ} (hx : x≠0) (hy : y≠0) :
    (((p ↔ 0<x) ↔ (p ↔ 0<y)) ↔ 0<x*y) := by
  rcases lt_or_gt_of_ne hx with X | X <;> rcases lt_or_gt_of_ne hy with Y | Y <;>
    by_cases hp : p <;> simp [hp,X,Y,X.not_gt,Y.not_gt,mul_pos_iff]

/-- The two three-literal Grassmann–Plücker clauses at a fixed pair of lifts. -/
theorem gp (i j a b c d : Vertex)
    (A : F.raw i j a b ≠ 0) (B : F.raw i j c d ≠ 0) (C : F.raw i j a c ≠ 0)
    (D : F.raw i j b d ≠ 0) (E : F.raw i j a d ≠ 0) (G : F.raw i j b c ≠ 0) :
    let x := (F.o i j a b ↔ F.o i j c d)
    let y := ¬(F.o i j a c ↔ F.o i j b d)
    let z := (F.o i j a d ↔ F.o i j b c)
    (x ∨ y ∨ z) ∧ (¬x ∨ ¬y ∨ ¬z) := by
  dsimp only
  have O (w x y z : Vertex) : F.o w x y z ↔ (F.polarity ↔ 0 < F.raw w x y z) := Iff.rfl
  simp only [O,sign_product F.polarity A B,sign_product F.polarity C D,sign_product F.polarity E G]
  have h := plucker (lift (i.map F.p)) (lift (j.map F.p)) (lift (a.map F.p))
    (lift (b.map F.p)) (lift (c.map F.p)) (lift (d.map F.p))
  change F.raw i j a b * F.raw i j c d - F.raw i j a c * F.raw i j b d +
    F.raw i j a d * F.raw i j b c = 0 at h
  constructor <;> by_contra! hn <;> obtain ⟨_,_,_⟩ := hn <;> linarith

/-- Circuits are checked for any distinguished vertex. The signs alternate
with the omitted vertex's position in the ordered five-tuple. -/
theorem circuit (a b c d e : Vertex)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (ae : a≠e) (nz : F.raw a c d e ≠ 0) :
    (¬F.o a c d e ∨ F.o a b d e ∨ ¬F.o a b c e ∨ F.o a b c d) ∧
    (F.o a c d e ∨ ¬F.o a b d e ∨ F.o a b c e ∨ ¬F.o a b c d) := by
  have inj : Function.Injective (Option.map F.p) := Option.map_injective F.p.injective
  have h := circuit_split _ _ _ _ _ (inj.ne ab) (inj.ne ac) (inj.ne ad) (inj.ne ae) nz
  unfold o
  by_cases hp : F.polarity <;> simp only [hp,true_iff,false_iff] <;>
    obtain ⟨h₁,h₂⟩ := h <;> constructor <;>
    first | (rcases h₁ with H|H|H|H <;> simp_all only [neg_pos,not_lt,not_not] <;> grind)
          | (rcases h₂ with H|H|H|H <;> simp_all only [neg_lt_zero,not_lt,not_not] <;> grind)

#print axioms gp
#print axioms circuit
end Erdos831.RankedPlane.Frame
