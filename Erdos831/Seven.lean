module

public import Erdos831.Witness

@[expose] public section

namespace Erdos831.Seven
open EuclideanGeometry

/-- Coefficients of a + b√33 in the displayed witness. -/
abbrev K := ℚ × ℚ
def add (x y : K) : K := (x.1+y.1,x.2+y.2)
def sub (x y : K) : K := (x.1-y.1,x.2-y.2)
def mul (x y : K) : K := (x.1*y.1+33*x.2*y.2,x.1*y.2+x.2*y.1)
def norm (x : K) : ℚ := x.1^2-33*x.2^2
noncomputable def ev (x : K) : ℝ := x.1 + x.2 * Real.sqrt 33
@[simp] theorem ev_add (x y : K) : ev (add x y) = ev x + ev y := by
  simp [ev, add]; ring
@[simp] theorem ev_sub (x y : K) : ev (sub x y) = ev x - ev y := by
  simp [ev, sub]; ring
@[simp] theorem ev_mul (x y : K) : ev (mul x y) = ev x * ev y := by
  simp [ev,mul]
  linear_combination -(x.2:ℝ)*(y.2:ℝ)*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 33)
theorem ev_ne {x : K} (h : norm x ≠ 0) : ev x ≠ 0 := by
  intro e
  apply h
  unfold ev at e
  have hz : (x.1:ℝ)^2-33*(x.2:ℝ)^2 = 0 := by
    linear_combination ((x.1:ℝ)-(x.2:ℝ)*Real.sqrt 33)*e +
      (x.2:ℝ)^2*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 33)
  unfold norm
  exact_mod_cast hz

abbrev XY := K × K
def coord : Fin 7 → XY := ![
  ((2,0),(0,0)), ((-1,0),(1,0)), ((-1,0),(-1,0)),
  ((1,0),(2,-1/3)), ((-7/2,1/2),(-1/2,1/6)), ((5/2,-1/2),(-3/2,1/6)),
  ((0,0),(0,0))]
def code : Fin 8 → K := ![(24,-4),(21/2,-3/2),(171/8,-27/8),(72,-12),
  (4,0),(27/2,-3/2),(12,0),(36,0)]
noncomputable def emb (a : XY) : ℝ² :=
  WithLp.toLp 2 ![ev a.1,Real.sqrt 3 * ev a.2]
def area (a b c : XY) := sub (mul (sub b.1 a.1) (sub c.2 a.2))
  (mul (sub b.2 a.2) (sub c.1 a.1))
def edge (a b : XY) := add (mul (sub b.1 a.1) (sub b.1 a.1))
  (mul (3,0) (mul (sub b.2 a.2) (sub b.2 a.2)))
def circle (a b c d : XY) :=
  add (sub (mul (edge a b) (area a c d)) (mul (edge a c) (area a b d)))
    (mul (edge a d) (area a b c))
theorem det_emb (a b c : XY) : det (emb a) (emb b) (emb c) = Real.sqrt 3 * ev (area a b c) := by
  simp only [area, ev_sub, ev_mul]
  change (ev b.1 - ev a.1) * (Real.sqrt 3 * _ - Real.sqrt 3 * _) -
    (Real.sqrt 3 * _ - Real.sqrt 3 * _) * (ev c.1 - ev a.1) = _
  ring
theorem edge_emb (a b : XY) : edgeSq (emb a) (emb b) = ev (edge a b) := by
  simp only [edge,ev_add,ev_sub,ev_mul]
  have hc : ev (3,0) = 3 := by norm_num [ev]
  rw [hc]
  change (ev b.1 - ev a.1)^2 + (Real.sqrt 3 * _ - Real.sqrt 3 * _)^2 = _
  linear_combination (ev b.2 - ev a.2)^2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

private theorem tri_table : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    norm (area (coord i) (coord j) (coord k)) ≠ 0 := by decide +kernel
private theorem quad_table : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    norm (circle (coord i) (coord j) (coord k) (coord l)) ≠ 0 := by decide +kernel

def radiusCodeEq (i j k : Fin 7) (t : Fin 8) : Prop :=
  let a := coord i
  let b := coord j
  let c := coord k
  mul (12,0) (mul (mul (area a b c) (area a b c)) (code t)) =
    mul (mul (edge a b) (edge a c)) (edge b c)

private theorem rad_table : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∃ t, radiusCodeEq i j k t := by
  unfold radiusCodeEq
  decide +kernel

noncomputable def pt (i : Fin 7) := emb (coord i)
noncomputable def sqRadius (t : Fin 8) := ev (code t)

theorem pt_inj : Function.Injective pt := by
  intro i j eq
  by_contra ne
  have tab : ∀ i j : Fin 7, i ≠ j → ∃ k : Fin 7, i ≠ k ∧ j ≠ k := by decide +kernel
  obtain ⟨k,ik,jk⟩ := tab i j ne
  have h := mul_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<3))
    (ev_ne (tri_table i j k ne ik jk))
  change emb (coord i) = emb (coord j) at eq
  rw [← det_emb,eq] at h
  exact h (by simp [det])

theorem code_identity {i j k t} (ht : radiusCodeEq i j k t) :
    4 * det (pt i) (pt j) (pt k)^2 * sqRadius t =
      edgeSq (pt i) (pt j) * edgeSq (pt i) (pt k) * edgeSq (pt j) (pt k) := by
  unfold pt sqRadius
  have he := congrArg ev ht
  change ev (mul (12,0) _) = ev (mul _ _) at he
  simp only [ev_mul] at he
  have h12 : ev (12,0) = 12 := by norm_num [ev]
  rw [h12] at he
  simp only [det_emb,edge_emb,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  linear_combination he

theorem properties : (coordinateSet pt).card = 7 ∧ InGeneralPosition (coordinateSet pt : Set ℝ²) ∧
    circleRadii (coordinateSet pt : Set ℝ²) ⊆ (radiusSet sqRadius : Set ℝ) := by
  apply coordinate_properties (fun i => emb (coord i)) (fun t => ev (code t))
  · exact pt_inj
  · intro i j k ij ik jk
    rw [det_emb]
    exact mul_ne_zero (by positivity) (ev_ne (tri_table i j k ij ik jk))
  · intro i j k l ij ik il jk jl kl
    have hn := mul_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<3))
      (ev_ne (quad_table i j k l ij ik il jk jl kl))
    simp only [edge_emb,det_emb]
    simp only [circle,ev_add,ev_sub,ev_mul] at hn
    contrapose! hn
    linear_combination hn
  · intro i j k ij ik jk
    obtain ⟨t,ht⟩ := rad_table i j k ij ik jk
    use t
    exact code_identity ht

theorem upper_seven : h 7 ≤ 8 :=
  upper_of_properties properties.1 properties.2.1 properties.2.2

theorem exact_count : numRadii (coordinateSet pt : Set ℝ²) = 8 := by
  classical
  have ht : ∀ t : Fin 8, ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ radiusCodeEq i j k t := by
    unfold radiusCodeEq
    decide +kernel
  have attained (t : Fin 8) : Real.sqrt (sqRadius t) ∈ circleRadii (coordinateSet pt : Set ℝ²) := by
    obtain ⟨i,j,k,ij,ik,jk,ht⟩ := ht t
    apply triple_attains pt (pt_inj.ne ij) (pt_inj.ne ik) (pt_inj.ne jk) _ (code_identity ht)
    simp only [pt, det_emb]
    exact mul_ne_zero (by positivity) (ev_ne (tri_table i j k ij ik jk))
  have eq : circleRadii (coordinateSet pt : Set ℝ²) = (radiusSet sqRadius : Set ℝ) := by
    refine Set.Subset.antisymm properties.2.2 ?_
    intro r hr
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp (show r ∈ radiusSet sqRadius from hr)
    exact attained t
  have pos (i : Fin 8) : 0 ≤ sqRadius i := by
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 33)
    have hb : Real.sqrt 33 < 6 := by nlinarith [Real.sqrt_nonneg 33]
    fin_cases i <;> norm_num [sqRadius, code, ev] <;> linarith
  have inj : Function.Injective (fun i => Real.sqrt (sqRadius i)) := by
    intro i j eq
    by_contra ne
    have nz : ∀ i j, i ≠ j → norm (sub (code i) (code j)) ≠ 0 := by decide +kernel
    have hne := ev_ne (nz i j ne)
    rw [ev_sub] at hne
    exact hne (sub_eq_zero.mpr ((Real.sqrt_inj (pos _) (pos _)).mp eq))
  rw [numRadii,eq,Set.ncard_coe_finset,radiusSet, Finset.card_image_of_injective _ inj]
  simp

#print axioms exact_count
#print axioms upper_seven
end Erdos831.Seven
