/-
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

-- Definition excerpts from google-deepmind/formal-conjectures
-- revision 599cfdfc8758de33186b134b3da34563305b7e9c.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Data.Set.Card

@[expose] public section

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Set
variable {α : Type*}
protected def Triplewise (s : Set α) (r : α → α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z


end Set
open scoped EuclideanGeometry
namespace EuclideanGeometry

variable {V P : Type*} {n : ℕ}

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- We say a subset `A` of points in the plane is non-trilinear
if it contains no three points that lie on the same line. -/
def NonTrilinear (A : Set P) : Prop :=
  A.Triplewise (fun x y z ↦ ¬ Collinear ℝ {x, y, z})
/-- `NoFourConcyclic X` means that no four distinct points of `X` lie on a common circle.

In the plane, `Cospherical` means lying on a common circle. Four distinct collinear points are
never cospherical, so collinear points are allowed. Stated for `Set ℝ²`; a `Finset` argument
coerces. -/
def NoFourConcyclic (X : Set ℝ²) : Prop :=
  ∀ T ⊆ X, T.ncard = 4 → ¬Cospherical T

/-- A collection $x_1, \dots, x_n\in\mathbb{R}^2$ is in _general position_
if no three are collinear and no four lie on a circle.

Stated for `Set ℝ²` so that infinite collections are covered; a `Finset` argument coerces. -/
def InGeneralPosition (X : Set ℝ²) : Prop :=
  NonTrilinear X ∧ NoFourConcyclic X

end EuclideanGeometry
open EuclideanGeometry
namespace Erdos831

/-- The set of radii of the circles passing through at least three points of `P`. A circle is a
`Sphere ℝ²` (a centre and a radius), and we collect the radii of those spheres that contain at
least three points of `P`. For a finite `P` this set is finite, since three distinct points lie on
at most one circle. -/
def circleRadii (P : Set ℝ²) : Set ℝ :=
  (fun s : Sphere ℝ² ↦ s.radius) '' {s : Sphere ℝ² | 3 ≤ {p ∈ P | p ∈ s}.ncard}

/-- The number of circles of different radii passing through three points of `P`. -/
noncomputable def numRadii (P : Set ℝ²) : ℕ :=
  (circleRadii P).ncard

/-- `h n` is the minimum, over all sets `P` of `n` points of the plane in general position (no
three on a line, no four on a circle), of the number `numRadii P` of different radii of circles
through three points of `P`. In Erdős's words, `h n` is the largest integer such that every such
`P` determines at least `h n` circles of different radii.

Admissible `P` exist for every `n`: the points $(i, i^2)$, $1 \le i \le n$, have no three on a
line, and four points $(t_j, t_j^2)$ of the parabola lie on a circle only if $\sum_j t_j = 0$.
Hence the set below is nonempty and `sInf` is a true minimum. For $n \le 2$ no circle passes
through three points and `h n = 0`. -/
noncomputable def h (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ P : Finset ℝ², P.card = n ∧ InGeneralPosition (P : Set ℝ²) ∧
    numRadii (P : Set ℝ²) = k}

/-- A set of `n` points in general position determining `k` different radii gives
`h n ≤ k`. -/
theorem h_le {n : ℕ} (P : Finset ℝ²) (hcard : P.card = n) (hP : InGeneralPosition (P : Set ℝ²)) :
    h n ≤ numRadii (P : Set ℝ²) :=
  Nat.sInf_le ⟨P, hcard, hP, rfl⟩

end Erdos831
