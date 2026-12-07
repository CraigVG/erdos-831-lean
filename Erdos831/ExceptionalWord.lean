module

public import Erdos831.ExceptionalPoints

@[expose] public section

open EuclideanGeometry ComplexConjugate
namespace Erdos831.Centers
open Laurent
noncomputable section

theorem impossible : ¬ Nonempty (Labelled word) := by
  rintro ⟨L⟩
  obtain ⟨R,a,b,c,d,hR,ha,hb,hc,hd,ca,cb,cc,cd,hx⟩ := centers_exist L
  let P (i : Fin 5) := L.p i.val
  let X := fun i : Fin 5 => scaled (L.p 0) (P i) R
  let Y := fun i : Fin 5 => conj (X i)
  have hy : Y = locations a⁻¹ b⁻¹ c⁻¹ d⁻¹ := by
    funext i
    change conj ((fun j : Fin 5 => scaled (L.p 0) (L.p j) R) i) = _
    rw [hx]
    fin_cases i <;> simp [locations,map_add,map_pow,ca,cb,cc,cd]
  let U := (c*d/(a*b)).re
  let V := (b*d/(a*c)).re
  let W := (a*d/(b*c)).re
  have castU : (U:ℂ) = A a b c d := by
    apply real_halfCos; simp [ca,cb,cc,cd,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  have castV : (V:ℂ) = B a b c d := by
    apply real_halfCos; simp [ca,cb,cc,cd,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  have castW : (W:ℂ) = C a b c d := by
    apply real_halfCos; simp [ca,cb,cc,cd,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  let E (i j : Fin 5) := edgeSq (P i) (P j)/R^2
  let D (i j k : Fin 5) := 4*det (P i) (P j) (P k)^2/R^4
  have ec (i j : Fin 5) : edge X Y i j = (E i j : ℂ) := location_edge _ _ _ _ _
  have dc (i j k : Fin 5) : -(delta X Y i j k)^2 = (D i j k : ℂ) := location_area _ _ _ _ _ _
  have cert := center_identities a b c d ha hb hc hd
  change X = locations a b c d at hx
  unfold identities at cert
  rw [← hx,← hy,← castU,← castV,← castW] at cert
  simp only [ec,dc] at cert
  have h : E 1 4 = 4*(1-U*V+W*(V-U)) ∧ E 2 3 = 4*(1-U*V-W*(V-U)) ∧
      4*(U-V)^2=E 1 2*E 1 3 ∧ D 0 1 4=4*E 0 1*E 0 4*(1-U^2) ∧
      D 0 2 3=4*E 0 2*E 0 3*(1-V^2) ∧ D 1 2 3=4*E 1 2*E 1 3*(1-W^2) ∧
      D 1 2 4=4*E 1 2*E 2 4*(1-W^2) := by exact_mod_cast cert
  obtain ⟨ep,em,uv,du,dv,dw,dw'⟩ := h
  have pos (i j : Fin 5) (ne : i≠j) : 0 < E i j := by
    have pn : P j ≠ P i := L.inj _ _ j.isLt i.isLt (Fin.val_ne_of_ne ne.symm)
    dsimp [E]; rw [edgeSq_eq]; exact div_pos (sq_pos_of_pos (dist_pos.mpr pn)) (sq_pos_of_pos hR)
  let radius (t : Nat) := (L.sphere t).radius/R
  have scale (i j k : Fin 5) (t : Nat) (ok : t<10 ∧ i.val∈triples[t]! ∧ j.val∈triples[t]! ∧ k.val∈triples[t]!) :
      radius t ^ 2 * D i j k = E i j*E i k*E j k := by
    have orig := radius_identity (mem_sphere.mp (L.mem _ _ ok.1 ok.2.1)) (mem_sphere.mp (L.mem _ _ ok.1 ok.2.2.1))
      (mem_sphere.mp (L.mem _ _ ok.1 ok.2.2.2))
    dsimp [radius,D,E,P]
    field_simp [hR.ne']
    linear_combination orig
  have cancel (r x y z q : ℝ) (nx : x ≠ 0) (ny : y ≠ 0)
      (H : r^2*(4*x*y*(1-q^2)) = x*y*z) : z = 4*r^2*(1-q^2) := by
    apply mul_left_cancel₀ (a := x*y) (mul_ne_zero nx ny)
    linear_combination -H
  have r₁ := scale 0 1 4 2 (by decide +kernel)
  have r₂ := scale 0 2 3 3 (by decide +kernel)
  have r₃ := scale 1 2 3 6 (by decide +kernel)
  have r₄ := scale 1 2 4 7 (by decide +kernel)
  rw [du] at r₁; rw [dv] at r₂; rw [dw] at r₃; rw [dw'] at r₄
  rw [show E 1 2 * E 1 4 * E 2 4 = E 1 2 * E 2 4 * E 1 4 by ring] at r₄
  have eq₁ := cancel _ _ _ _ _ (pos 0 1 (by decide)).ne' (pos 0 4 (by decide)).ne' r₁
  have eq₂ := cancel _ _ _ _ _ (pos 0 2 (by decide)).ne' (pos 0 3 (by decide)).ne' r₂
  have eq₃ := cancel _ _ _ _ _ (pos 1 2 (by decide)).ne' (pos 1 3 (by decide)).ne' r₃
  have eq₄ := cancel _ _ _ _ _ (pos 1 2 (by decide)).ne' (pos 2 4 (by decide)).ne' r₄
  have aR : radius 2 = radius 6 := congrArg (· / R) (L.radii _ _ (by decide : 2<10) (by decide : 6<10) (by decide +kernel))
  have bR : radius 3 = radius 7 := congrArg (· / R) (L.radii _ _ (by decide : 3<10) (by decide : 7<10) (by decide +kernel))
  rw [aR] at eq₁; rw [bR] at eq₂
  have lt_sq (r u l : ℝ) (hl : 0<l) (hh : l = 4*r^2*(1-u^2)) : u^2<1 := by
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤4*r^2) (sub_nonpos.mpr hn)]
  apply LowerFive.exceptional_obstruction U V W (lt_sq _ _ _ (pos 1 4 (by decide)) eq₁)
    (lt_sq _ _ _ (pos 2 3 (by decide)) eq₂)
  · intro hUV
    rw [hUV,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero] at uv
    exact (mul_pos (pos 1 2 (by decide)) (pos 1 3 (by decide))).ne uv
  · linear_combination (1-W^2)/4*(eq₁-ep) - (1-U^2)/4*(eq₃-em)
  · linear_combination (1-W^2)/4*(eq₂-em) - (1-V^2)/4*(eq₄-ep)

#print axioms impossible
end
end Erdos831.Centers
