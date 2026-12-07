module

public import Erdos831.Coloring
public import Erdos831.CenterGeometry
public import Erdos831.Exceptional

@[expose] public section

open EuclideanGeometry ComplexConjugate
namespace Erdos831.Centers
open Laurent
noncomputable section

def word : List Nat := [0,0,1,2,0,0,1,2,2,1]

theorem centers_exist (L : Labelled word) :
    ∃ (R : ℝ) (a b c d : ℂ), 0 < R ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      conj a = a⁻¹ ∧ conj b = b⁻¹ ∧ conj c = c⁻¹ ∧ conj d = d⁻¹ ∧
      (fun i : Fin 5 => scaled (L.p 0) (L.p i) R) = locations a b c d := by
  let R := (L.sphere 0).radius
  have mem (t v : Nat) (ok : t<10 ∧ v ∈ triples[t]!) := L.mem t v ok.1 ok.2
  have rad (i j : Nat) (ok : i<10 ∧ j<10 ∧ word[i]! = word[j]!) := L.radii i j ok.1 ok.2.1 ok.2.2
  have pos : 0 < R := by
    have A := mem 0 0 (by decide +kernel)
    have B := mem 0 1 (by decide +kernel)
    apply lt_of_le_of_ne (Sphere.radius_nonneg_of_mem A)
    intro e
    have h0 := mem_sphere.mp A
    have h1 := mem_sphere.mp B
    change 0 = (L.sphere 0).radius at e
    rw [← e,dist_eq_zero] at h0 h1
    exact (L.inj 0 1 (by decide) (by decide) (by decide)) (h0.trans h1.symm)
  have roots (t : Nat) (ok : t<10 ∧ 0 ∈ triples[t]! ∧ word[t]! = word[0]!) :=
    square_root_unit (scaled_center_unit (L.mem _ _ ok.1 ok.2.1) (L.radii t 0 ok.1 (by decide) ok.2.2) pos.ne')
  obtain ⟨a,na,aa,ca⟩ := roots 0 (by decide +kernel)
  obtain ⟨b,nb,bb,cb⟩ := roots 1 (by decide +kernel)
  obtain ⟨c,nc,cc,ccj⟩ := roots 4 (by decide +kernel)
  obtain ⟨d,nd,dd,cd⟩ := roots 5 (by decide +kernel)
  refine ⟨R,a,b,c,d,pos,na,nb,nc,nd,ca,cb,ccj,cd,?_⟩
  have sums (i t u j k : Nat) (ok : i<5 ∧ j<5 ∧ k<5 ∧ 0≠i ∧ 0≠j ∧ 0≠k ∧ i≠j ∧ i≠k ∧ j≠k ∧
      t<10 ∧ u<10 ∧ 0∈triples[t]! ∧ i∈triples[t]! ∧ j∈triples[t]! ∧ 0∈triples[u]! ∧
      i∈triples[u]! ∧ k∈triples[u]! ∧ word[t]! = word[u]!) :
      scaled (L.p 0) (L.p i) R = scaled (L.p 0) (L.sphere t).center R +
        scaled (L.p 0) (L.sphere u).center R := by
    obtain ⟨hi,hj,hk,oi,oj,ok,ij,ik,jk,ht,hu,ot,it,jt,ou,iu,ku,colors⟩ := ok
    have S := L.mem _ _ ht ot
    have T := L.mem _ _ ht it
    have ne := sphere_ne L (by decide : 0<5) hi hj hk oi oj ok ij ik jk S T (L.mem _ _ ht jt) (L.mem _ _ hu ku)
    unfold scaled
    rw [← add_div]
    exact congrArg (· / (R:ℂ)) (second_intersection (L.inj _ _ (by decide) hi oi)
      S (L.mem _ _ hu ou) T (L.mem _ _ hu iu) ne (L.radii _ _ ht hu colors))
  funext i
  fin_cases i
  · change Direction.z (L.p 0) (L.p 0)/(R:ℂ) = 0
    rw [show Direction.z (L.p 0) (L.p 0) = 0 by apply Complex.ext <;> simp [Direction.z],zero_div]
  · change scaled _ (L.p 1) R = a^2+b^2
    rw [aa,bb]; exact sums 1 0 1 2 3 (by decide +kernel)
  · change scaled _ (L.p 2) R = a^2+c^2
    rw [aa,cc]; exact sums 2 0 4 1 4 (by decide +kernel)
  · change scaled _ (L.p 3) R = b^2+d^2
    rw [bb,dd]; exact sums 3 1 5 1 4 (by decide +kernel)
  · change scaled _ (L.p 4) R = c^2+d^2
    rw [cc,dd]; exact sums 4 4 5 2 3 (by decide +kernel)
end
end Erdos831.Centers
