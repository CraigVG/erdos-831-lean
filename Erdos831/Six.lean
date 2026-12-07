module

public import Erdos831.Quadratic
public import Erdos831.Hyperbola

@[expose] public section

namespace Erdos831.Six
open Radical EuclideanGeometry

abbrev A := Ext (6 : ℚ)
def u : A := ⟨2/5,-1/10⟩
abbrev F := Ext u
def x : F := ⟨0,1⟩

def invA (z : A) : A := ⟨z.re / N z, -z.im / N z⟩
def invF (z : F) : F := ⟨z.re * invA (N z), -z.im * invA (N z)⟩
def X : Fin 3 → F := ![x,x*(10*x^2-7)*invF (7*x^2-4),-2*x]
def s (i : Fin 3) := (1+X i)*invF (1-X i)
def B := s 0*s 1*s 2
def idx : Fin 6 → Fin 3 := ![0,0,1,1,2,2]
def plus : Fin 6 → Bool := ![true,false,true,false,true,false]
def square (i : Fin 6) := s (idx i)

def numerator (a b c : F) := (a*b+B)*(a*c+B)*(b*c+B)
def denominator (a b c : F) := 4*B*a*b*c
def base := numerator (s 0) (s 1) (s 2) * invF (denominator (s 0) (s 1) (s 2))
def rel : Fin 5 → F := ![32*x^2-4,1,12*invF 5-8*x^2,16*invF 5-4*x^2,6-8*x^2]
def code (t : Fin 5) := base * rel t
def nn (z : F) := N (N z)

def posA : A → Bool := positive (fun q : ℚ => decide (0 < q))
def posF : F → Bool := positive posA

noncomputable def evalA : A →+* ℝ := val (Rat.castHom ℝ) (Real.sqrt 6) (by norm_num)
theorem posA_sound (z : A) (h : posA z) : 0 < evalA z := by
  apply positive_sound _ _ _ (by positivity) _ _ _ h
  intro q hq
  change 0 < (q:ℝ)
  exact_mod_cast of_decide_eq_true hq

theorem u_pos : 0 < evalA u := posA_sound _ (by decide +kernel)
noncomputable def ev : F →+* ℝ := val evalA (Real.sqrt (evalA u)) (Real.sq_sqrt u_pos.le)
theorem posF_sound (z : F) (h : posF z) : 0 < ev z :=
  positive_sound _ _ _ (Real.sqrt_pos.mpr u_pos) _ posA_sound _ h
theorem ev_nz {z : F} (h : nn z ≠ 0) : ev z ≠ 0 := by
  apply nonzero
  apply nonzero
  change ((nn z : ℚ) : ℝ) ≠ 0
  exact_mod_cast h

private theorem sq_pos_table : ∀ i, posF (square i) := by decide +kernel
private theorem quad_table : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    nn (square i*square j*square k*square l-B^2) ≠ 0 := by decide +kernel

def radiusCodeEq (i j k : Fin 6) (t : Fin 5) : Prop :=
  denominator (square i) (square j) (square k) * code t = numerator (square i) (square j) (square k)
private theorem rad_table : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∃ t, radiusCodeEq i j k t := by
  unfold radiusCodeEq
  decide +kernel

noncomputable def param (i : Fin 6) : ℝ :=
  if plus i then Real.sqrt (ev (square i)) else -Real.sqrt (ev (square i))
noncomputable def K := Real.sqrt (ev B)
noncomputable def pt (i : Fin 6) := Hyperbola.point K (param i)

theorem param_sq (i : Fin 6) : param i ^ 2 = ev (square i) := by
  unfold param
  split <;> simp [Real.sq_sqrt (posF_sound _ (sq_pos_table i)).le]

theorem param_nz (i : Fin 6) : param i ≠ 0 := by
  intro h
  have e := param_sq i
  rw [h,zero_pow (by decide : 2 ≠ 0)] at e
  exact (posF_sound _ (sq_pos_table i)).ne e

theorem param_inj : Function.Injective param := by
  intro i j he
  by_contra ne
  have test : ∀ i j, i ≠ j → nn (square i-square j) ≠ 0 ∨ plus i ≠ plus j := by decide +kernel
  rcases test i j ne with hz | hs
  · apply ev_nz hz
    rw [map_sub,← param_sq,← param_sq,he,sub_self]
  · have sign (l : Fin 6) : 0 < param l ↔ plus l = true := by
      have := Real.sqrt_pos.mpr (posF_sound _ (sq_pos_table l))
      unfold param
      split <;> simp_all
    apply hs
    exact Bool.eq_iff_iff.mpr (by rw [← sign,← sign,he])

theorem pt_inj : Function.Injective pt := by
  intro i j h
  exact param_inj (congrArg (fun p : ℝ² => p 0) h)

theorem B_pos : 0 < ev B := posF_sound _ (by decide +kernel)
theorem K_sq : K^2 = ev B := Real.sq_sqrt B_pos.le
theorem K_nz : K ≠ 0 := (Real.sqrt_pos.mpr B_pos).ne'

theorem det_nz {i j k : Fin 6} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    det (pt i) (pt j) (pt k) ≠ 0 := by
  rw [pt,pt,pt,Hyperbola.det_eq _ (param_nz _) (param_nz _) (param_nz _)]
  exact div_ne_zero (by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero K_nz (sub_ne_zero.mpr (param_inj.ne ij.symm)))
      (sub_ne_zero.mpr (param_inj.ne ik.symm))) (sub_ne_zero.mpr (param_inj.ne jk.symm)))
    (mul_ne_zero (mul_ne_zero (param_nz _) (param_nz _)) (param_nz _))

theorem code_identity {i j k t} (h : radiusCodeEq i j k t) :
    4 * det (pt i) (pt j) (pt k)^2 * ev (code t) =
      edgeSq (pt i) (pt j) * edgeSq (pt i) (pt k) * edgeSq (pt j) (pt k) := by
  apply Hyperbola.radius_eq (param_nz _) (param_nz _) (param_nz _)
  unfold radiusCodeEq denominator numerator at h
  simpa only [Hyperbola.radiusDen,Hyperbola.radiusNum,param_sq,K_sq,denominator,numerator,
    map_mul,map_add,map_ofNat] using congrArg ev h

theorem properties : (coordinateSet pt).card = 6 ∧ InGeneralPosition (coordinateSet pt : Set ℝ²) ∧
    circleRadii (coordinateSet pt : Set ℝ²) ⊆ (radiusSet (fun t => ev (code t)) : Set ℝ) := by
  apply coordinate_properties pt _ pt_inj (fun _ _ _ => det_nz)
  · intro i j k l ij ik il jk jl kl
    change Hyperbola.circleExpr _ _ _ _ ≠ 0
    rw [pt,pt,pt,pt,Hyperbola.circle_eq _ (param_nz _) (param_nz _) (param_nz _) (param_nz _)]
    have diff {a b : Fin 6} (ne : a ≠ b) : param b - param a ≠ 0 :=
      sub_ne_zero.mpr (param_inj.ne ne.symm)
    have hp : param i*param j*param k*param l-K^2 ≠ 0 := by
      intro z
      have hn := ev_nz (quad_table i j k l ij ik il jk jl kl)
      apply hn
      simp only [map_sub,map_mul,map_pow,← param_sq,← K_sq]
      have h := congrArg (fun v : ℝ => v^2) (sub_eq_zero.mp z)
      simpa only [mul_pow,sub_eq_zero] using h
    apply div_ne_zero
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero K_nz (diff ij)) (diff ik)) (diff il)) (diff jk)) (diff jl)) (diff kl)) hp
    · exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (param_nz _) (param_nz _))
        (param_nz _)) (param_nz _))
  · intro i j k ij ik jk
    obtain ⟨t,ht⟩ := rad_table i j k ij ik jk
    exact ⟨t,code_identity ht⟩

theorem upper_six : h 6 ≤ 5 := upper_of_properties properties.1 properties.2.1 properties.2.2
theorem exact_count : numRadii (coordinateSet pt : Set ℝ²) = 5 := by
  classical
  have hit : ∀ t : Fin 5, ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ radiusCodeEq i j k t := by
    unfold radiusCodeEq
    decide +kernel
  have eq : circleRadii (coordinateSet pt : Set ℝ²) = (radiusSet (fun t => ev (code t)) : Set ℝ) := by
    refine Set.Subset.antisymm properties.2.2 ?_
    intro r hr
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp (show r ∈ radiusSet (fun t => ev (code t)) from hr)
    obtain ⟨i,j,k,ij,ik,jk,h⟩ := hit t
    exact triple_attains pt (pt_inj.ne ij) (pt_inj.ne ik) (pt_inj.ne jk) (det_nz ij ik jk)
      (code_identity h)
  have positive_codes : ∀ t, posF (code t) := by decide +kernel
  have inj : Function.Injective (fun t => Real.sqrt (ev (code t))) := by
    intro t u h
    by_contra ne
    have tab : ∀ t u, t ≠ u → nn (code t-code u) ≠ 0 := by decide +kernel
    apply ev_nz (tab t u ne)
    rw [map_sub,sub_eq_zero]
    exact (Real.sqrt_inj (posF_sound _ (positive_codes t)).le (posF_sound _ (positive_codes u)).le).mp h
  rw [numRadii,eq,Set.ncard_coe_finset,radiusSet,Finset.card_image_of_injective _ inj]
  simp

#print axioms exact_count
#print axioms upper_six
end Erdos831.Six
