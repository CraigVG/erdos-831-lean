module

public import Erdos831.Witness

@[expose] public section

namespace Erdos831.LowerFive
open EuclideanGeometry

/-- Three distinct circles on a common chord cannot have the same radius. -/
theorem chord_rule {a b : ℝ²} (hab : a ≠ b) {s t u : Sphere ℝ²}
    (sa : a ∈ s) (sb : b ∈ s) (ta : a ∈ t) (tb : b ∈ t) (ua : a ∈ u) (ub : b ∈ u)
    (st : s ≠ t) (su : s ≠ u) (tu : t ≠ u) (r₁ : s.radius = t.radius)
    (r₂ : s.radius = u.radius) : False := by
  let A : Sphere ℝ² := ⟨a,s.radius⟩
  let B : Sphere ℝ² := ⟨b,s.radius⟩
  have AB : A ≠ B := fun eq => hab (congrArg Sphere.center eq)
  have hs : s.center ≠ t.center := (Sphere.center_ne_iff_ne_of_mem sa ta).mpr st
  have dual {c : ℝ²} {v : Sphere ℝ²} (hc : c ∈ v) (hr : v.radius = s.radius) :
      v.center ∈ (⟨c,s.radius⟩ : Sphere ℝ²) := by
    apply mem_sphere.mpr
    exact (dist_comm _ _).trans ((mem_sphere.mp hc).trans hr)
  have eq := eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
    (by simp : Module.finrank ℝ ℝ² = 2) AB hs
    (dual sa rfl) (dual ta r₁.symm) (dual ua r₂.symm)
    (dual sb rfl) (dual tb r₁.symm) (dual ub r₂.symm)
  rcases eq with eq | eq
  · exact ((Sphere.center_ne_iff_ne_of_mem sa ua).mpr su) eq.symm
  · exact ((Sphere.center_ne_iff_ne_of_mem ta ua).mpr tu) eq.symm

end Erdos831.LowerFive
