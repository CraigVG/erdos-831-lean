module

public import Erdos831.Geometry

@[expose] public section

namespace Erdos831.Centers
noncomputable section

/-- Normalized coordinates of the vertices 0, 12, 13, 24, 34 in terms of
square roots of the four unit circumcentres. -/
def locations (a b c d : ℂ) : Fin 5 → ℂ :=
  ![0,a^2+b^2,a^2+c^2,b^2+d^2,c^2+d^2]

def halfCos (z : ℂ) := (z+z⁻¹)/2
def A (a b c d : ℂ) := halfCos (c*d/(a*b))
def B (a b c d : ℂ) := halfCos (b*d/(a*c))
def C (a b c d : ℂ) := halfCos (a*d/(b*c))
def edge (x y : Fin 5 → ℂ) (i j : Fin 5) := (x j-x i)*(y j-y i)
def delta (x y : Fin 5 → ℂ) (i j k : Fin 5) := (x j-x i)*(y k-y i)-(y j-y i)*(x k-x i)

def identities (a b c d : ℂ) : Prop :=
  let x := locations a b c d
  let y := locations a⁻¹ b⁻¹ c⁻¹ d⁻¹
  let u := A a b c d
  let v := B a b c d
  let w := C a b c d
  edge x y 1 4 = 4*(1-u*v+w*(v-u)) ∧
  edge x y 2 3 = 4*(1-u*v-w*(v-u)) ∧
  4*(u-v)^2 = edge x y 1 2*edge x y 1 3 ∧
  -(delta x y 0 1 4)^2 = 4*edge x y 0 1*edge x y 0 4*(1-u^2) ∧
  -(delta x y 0 2 3)^2 = 4*edge x y 0 2*edge x y 0 3*(1-v^2) ∧
  -(delta x y 1 2 3)^2 = 4*edge x y 1 2*edge x y 1 3*(1-w^2) ∧
  -(delta x y 1 2 4)^2 = 4*edge x y 1 2*edge x y 2 4*(1-w^2)

set_option maxHeartbeats 6000000 in
theorem center_identities (a b c d : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    identities a b c d := by
  unfold identities
  dsimp [locations,edge,delta,A,B,C,halfCos]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> field_simp [ha,hb,hc,hd] <;> ring

#print axioms center_identities
end
end Erdos831.Centers
