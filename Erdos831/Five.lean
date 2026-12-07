module

public import Erdos831.Geometry
public import Erdos831.FiveArithmetic
public import Mathlib.Tactic.NormNum

@[expose] public section

open EuclideanGeometry
namespace Erdos831.Five

def coord : Fin 5 → Point := ![(0,0), (0,7), (2,6), (4,3), (6,9)]
def embed (a : Point) : ℝ² := WithLp.toLp 2 ![(a.1 : ℝ), (a.2 : ℝ)]
def pt (i : Fin 5) := embed (coord i)
noncomputable def config : Finset ℝ² := by classical exact Finset.univ.image pt

theorem mem_config {a : ℝ²} : a ∈ config ↔ ∃ i, pt i = a := by classical simp [config]

theorem pt_inj : Function.Injective pt := by
  have hi : ∀ i j, coord i = coord j → i = j := by decide +kernel
  intro i j h
  apply hi
  apply Prod.ext
  · have hh : ((coord i).1 : ℝ) = ((coord j).1 : ℝ) := congrArg (fun a : ℝ² => a 0) h
    exact_mod_cast hh
  · have hh : ((coord i).2 : ℝ) = ((coord j).2 : ℝ) := congrArg (fun a : ℝ² => a 1) h
    exact_mod_cast hh

theorem card_config : config.card = 5 := by
  classical
  simp [config, Finset.card_image_of_injective _ pt_inj]

theorem castArea (a b c : Point) : (area a b c : ℝ) = det (embed a) (embed b) (embed c) := by
  push_cast [area]
  rfl

theorem castEdge (a b : Point) : (distSq a b : ℝ) = edgeSq (embed a) (embed b) := by
  push_cast [distSq]
  rfl

theorem generalPosition : InGeneralPosition (config : Set ℝ²) := by
  constructor
  · intro a ha b hb c hc hab hbc hac col
    obtain ⟨i,rfl⟩ := mem_config.mp ha
    obtain ⟨j,rfl⟩ := mem_config.mp hb
    obtain ⟨k,rfl⟩ := mem_config.mp hc
    have hi : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → area (coord i) (coord j) (coord k) ≠ 0 := by decide +kernel
    apply hi i j k (fun e => hab (congrArg pt e)) (fun e => hbc (congrArg pt e)) (fun e => hac (congrArg pt e))
    exact_mod_cast (castArea ..).trans (det_of_collinear _ _ _ col)
  · intro T hT hn hs
    obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := Set.ncard_eq_four.mp hn
    obtain ⟨o,r,hm⟩ := hs
    obtain ⟨i,rfl⟩ := mem_config.mp (hT (show a ∈ _ by simp))
    obtain ⟨j,rfl⟩ := mem_config.mp (hT (show b ∈ _ by simp))
    obtain ⟨k,rfl⟩ := mem_config.mp (hT (show c ∈ _ by simp))
    obtain ⟨l,rfl⟩ := mem_config.mp (hT (show d ∈ _ by simp))
    have hi : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        circleDet (coord i) (coord j) (coord k) (coord l) ≠ 0 := by decide +kernel
    apply hi i j k l (fun e => hab (congrArg pt e)) (fun e => hac (congrArg pt e))
      (fun e => had (congrArg pt e)) (fun e => hbc (congrArg pt e)) (fun e => hbd (congrArg pt e))
      (fun e => hcd (congrArg pt e))
    have h := circleDet_of_sphere (hm (pt i) (by simp)) (hm (pt j) (by simp))
      (hm (pt k) (by simp)) (hm (pt l) (by simp))
    simp only [pt, ← castArea, ← castEdge] at h
    unfold circleDet
    exact_mod_cast h

def codes : Finset ℚ := {25/2,65/2,1625/162,1625/18}

noncomputable def radii : Finset ℝ := by classical exact codes.image (fun q : ℚ => Real.sqrt (q : ℝ))

theorem radius_of_three {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {s : Sphere ℝ²} (hi : pt i ∈ s) (hj : pt j ∈ s) (hk : pt k ∈ s) :
    s.radius = Real.sqrt ((radiusSq (coord i) (coord j) (coord k) : ℚ) : ℝ) := by
  have H := radius_identity (mem_sphere.mp hi) (mem_sphere.mp hj) (mem_sphere.mp hk)
  simp only [pt, ← castArea, ← castEdge] at H
  have nz : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → area (coord i) (coord j) (coord k) ≠ 0 := by decide +kernel
  have hn : ((area (coord i) (coord j) (coord k) : ℚ) : ℝ) ≠ 0 := by exact_mod_cast nz i j k hij hik hjk
  rw [← Real.sqrt_sq (show 0 ≤ s.radius by rw [← mem_sphere.mp hi]; exact dist_nonneg)]
  congr 1
  unfold radiusSq
  push_cast
  apply (eq_div_iff (by positivity)).mpr
  linarith only [H]

theorem radii_subset : circleRadii (config : Set ℝ²) ⊆ (radii : Set ℝ) := by
  rintro _ ⟨s,hs,rfl⟩
  have hf : {p ∈ (config : Set ℝ²) | p ∈ s}.Finite := config.finite_toSet.subset fun _ h => h.1
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := (Set.two_lt_ncard_iff hf).mp hs
  obtain ⟨i,rfl⟩ := mem_config.mp ha.1
  obtain ⟨j,rfl⟩ := mem_config.mp hb.1
  obtain ⟨k,rfl⟩ := mem_config.mp hc.1
  have ij := fun e => hab (congrArg pt e)
  have ik := fun e => hac (congrArg pt e)
  have jk := fun e => hbc (congrArg pt e)
  have hit : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → radiusSq (coord i) (coord j) (coord k) ∈ codes := by decide +kernel
  classical
  exact Finset.mem_image.mpr ⟨_,hit i j k ij ik jk,(radius_of_three ij ik jk ha.2 hb.2 hc.2).symm⟩

theorem upper_five : h 5 ≤ 4 := by
  apply (h_le config card_config generalPosition).trans
  apply (Set.ncard_le_ncard radii_subset radii.finite_toSet).trans
  rw [Set.ncard_coe_finset]
  exact (Finset.card_image_le).trans (show codes.card ≤ 4 by decide +kernel)

def centers : Fin 4 → Point := ![(-1/2,7/2),(9/2,7/2),(5/6,55/18),(19/2,1/6)]

theorem codes_nonneg {q : ℚ} (hq : q ∈ codes) : 0 ≤ q := by
  simp [codes] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> norm_num

theorem codes_attained (q : ℚ) (hq : q ∈ codes) :
    Real.sqrt (q : ℝ) ∈ circleRadii (config : Set ℝ²) := by
  have witness : ∃ t : Fin 4, ∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      distSq (coord i) (centers t) = q ∧ distSq (coord j) (centers t) = q ∧
      distSq (coord k) (centers t) = q := by
    simp [codes] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨t,i,j,k,ij,ik,jk,hi,hj,hk⟩ := witness
  let s : Sphere ℝ² := ⟨embed (centers t),Real.sqrt (q : ℝ)⟩
  have mem (n : Fin 5) (hn : distSq (coord n) (centers t) = q) :
      pt n ∈ {p ∈ (config : Set ℝ²) | p ∈ s} := by
    refine ⟨mem_config.mpr ⟨n,rfl⟩,mem_sphere.mpr ?_⟩
    change dist (pt n) (embed (centers t)) = Real.sqrt (q : ℝ)
    have he := (castEdge (coord n) (centers t)).trans (edgeSq_eq _ _)
    rw [hn,dist_comm] at he
    rw [he, Real.sqrt_sq dist_nonneg]; rfl
  refine ⟨s,?_,rfl⟩
  apply (Set.two_lt_ncard_iff (config.finite_toSet.subset fun _ h => h.1)).mpr
  exact ⟨_,_,_,mem i hi,mem j hj,mem k hk,pt_inj.ne ij,pt_inj.ne ik,pt_inj.ne jk⟩

theorem exact_count : numRadii (config : Set ℝ²) = 4 := by
  classical
  have he : circleRadii (config : Set ℝ²) = (radii : Set ℝ) := by
    apply Set.Subset.antisymm radii_subset
    rintro r hr
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp (show r ∈ radii from hr)
    exact codes_attained q hq
  rw [numRadii, he, Set.ncard_coe_finset]
  have inj : Set.InjOn (fun q : ℚ => Real.sqrt (q : ℝ)) (codes : Set ℚ) := by
    intro a ha b hb hab
    have ha' : (0:ℝ) ≤ (a:ℝ) := by exact_mod_cast codes_nonneg ha
    have hb' : (0:ℝ) ≤ (b:ℝ) := by exact_mod_cast codes_nonneg hb
    exact_mod_cast (Real.sqrt_inj ha' hb').mp hab
  exact (Finset.card_image_of_injOn inj).trans (show codes.card = 4 by decide +kernel)

#print axioms upper_five
#print axioms exact_count
end Erdos831.Five
