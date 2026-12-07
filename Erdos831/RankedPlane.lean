module

public import Erdos831.Deletions
public import Erdos831.ArcGeometry
public import Erdos831.LiftSigns
public import Erdos831.PencilGeometry
public import Mathlib.Data.Finset.Sort

@[expose] public section

open EuclideanGeometry Real
namespace Erdos831.RankedPlane

/-- All five-point deletions use the same increasing radius names. -/
theorem sorted_radii {P Q : Finset ℝ²} (sub : P ⊆ Q) (g : InGeneralPosition (Q : Set ℝ²))
    (card : P.card = 5) (few : numRadii (Q : Set ℝ²) ≤ 4) :
    ∃ R : Fin 4 ↪o ℝ, Set.range R = circleRadii (Q : Set ℝ²) ∧
      Set.range R = circleRadii (P : Set ℝ²) ∧ ∀ i, 0 < R i := by
  classical
  have eq := all_five_deletions_use_four sub g card few
  have size : numRadii (Q : Set ℝ²) = 4 :=
    le_antisymm few ((five_point_minimum P card (generalPosition_subset sub g)).trans
      (numRadii_mono_finset sub))
  let f := finite_circleRadii Q
  have fc : f.toFinset.card = 4 := by simpa [numRadii,Set.ncard_eq_toFinset_card _ f] using size
  let R := f.toFinset.orderEmbOfFin fc
  have rge : Set.range R = circleRadii (Q : Set ℝ²) := by
    rw [Finset.range_orderEmbOfFin,Set.Finite.coe_toFinset]
  refine ⟨R,rge,rge.trans eq.symm,?_⟩
  intro i
  have hi : R i ∈ circleRadii (Q : Set ℝ²) := rge ▸ Set.mem_range_self i
  obtain ⟨s,hs,hsi⟩ := hi
  obtain ⟨a,b,c,ha,hb,_,ab,_,_⟩ := (Set.two_lt_ncard_iff
    (Q.finite_toSet.subset (fun _ h => h.1))).mp hs
  have pos := dist_pos.mpr ab
  rw [← hsi]
  have h := dist_triangle a s.center b
  rw [dist_comm s.center b] at h
  have A : dist a s.center = s.radius := ha.2
  have B : dist b s.center = s.radius := hb.2
  linarith

/-- A labelled deletion with the four globally ordered radius values. -/
structure Frame where
  p : Fin 5 ↪ ℝ²
  R : Fin 4 ↪o ℝ
  pos : ∀ i, 0 < R i
  general : InGeneralPosition (Set.range p)
  radius_mem : circleRadii (Set.range p) ⊆ Set.range R

theorem frame_of_deletion {P Q : Finset ℝ²} (sub : P ⊆ Q) (g : InGeneralPosition (Q : Set ℝ²))
    (card : P.card = 5) (few : numRadii (Q : Set ℝ²) ≤ 4) :
    ∃ F : Frame, Set.range F.p = (P : Set ℝ²) ∧ Set.range F.R = circleRadii (Q : Set ℝ²) := by
  classical
  obtain ⟨R,rq,rp,pos⟩ := sorted_radii sub g card few
  let e := (P.equivFinOfCardEq card).symm
  let p : Fin 5 ↪ ℝ² := e.toEmbedding.trans (Function.Embedding.subtype _)
  have peq : Set.range p = (P : Set ℝ²) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩; exact (e i).property
    · intro hx
      obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
      exact ⟨i,congrArg Subtype.val hi⟩
  refine ⟨⟨p,R,pos,?_,?_⟩,peq,rq⟩
  · rw [peq]; exact generalPosition_subset sub g
  · rw [peq,rp]

namespace Frame
variable (F : Frame)

theorem noncol {i j k : Fin 5} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    ¬ Collinear ℝ {F.p i,F.p j,F.p k} :=
  F.general.1 (Set.mem_range_self _) (Set.mem_range_self _) (Set.mem_range_self _)
    (F.p.injective.ne ij) (F.p.injective.ne jk) (F.p.injective.ne ik)

theorem noncyc {i j k l : Fin 5} (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    ¬ Cospherical {F.p i,F.p j,F.p k,F.p l} := by
  apply F.general.2
  · intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact Set.mem_range_self _
  · exact Set.ncard_eq_four.mpr ⟨_,_,_,_,F.p.injective.ne ij,F.p.injective.ne ik,
      F.p.injective.ne il,F.p.injective.ne jk,F.p.injective.ne jl,F.p.injective.ne kl,rfl⟩

def Hits (i j k : Fin 5) (c : Fin 4) := ∃ s : Sphere ℝ²,
  F.p i ∈ s ∧ F.p j ∈ s ∧ F.p k ∈ s ∧ s.radius = F.R c

theorem has_rank {i j k : Fin 5} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    ∃ c, F.Hits i j k c := by
  let T : Affine.Triangle ℝ ℝ² := ⟨![F.p i,F.p j,F.p k],
    affineIndependent_iff_not_collinear_set.mpr (F.noncol ij jk ik)⟩
  have A : F.p i ∈ T.circumsphere := T.mem_circumsphere 0
  have B : F.p j ∈ T.circumsphere := T.mem_circumsphere 1
  have C : F.p k ∈ T.circumsphere := T.mem_circumsphere 2
  have h : T.circumsphere.radius ∈ circleRadii (Set.range F.p) := by
    refine ⟨T.circumsphere,?_,rfl⟩
    apply (Set.two_lt_ncard_iff ((Set.finite_range F.p).subset (fun _ h => h.1))).mpr
    exact ⟨_,_,_,⟨Set.mem_range_self _,A⟩,⟨Set.mem_range_self _,B⟩,⟨Set.mem_range_self _,C⟩,
      F.p.injective.ne ij,F.p.injective.ne ik,F.p.injective.ne jk⟩
  obtain ⟨c,hc⟩ := F.radius_mem h
  exact ⟨c,T.circumsphere,A,B,C,hc.symm⟩

theorem hits_perm {i j k : Fin 5} {c : Fin 4} (h : F.Hits i j k c) :
    F.Hits j i k c ∧ F.Hits i k j c := by
  obtain ⟨s,a,b,d,r⟩ := h
  exact ⟨⟨s,b,a,d,r⟩,⟨s,a,d,b,r⟩⟩

noncomputable def scale := edgeSq (F.p 0) (F.p 1)
noncomputable def d (i j : Fin 5) := edgeSq (F.p i) (F.p j) / F.scale
noncomputable def r (c : Fin 4) := (F.R c)^2 / F.scale
noncomputable def alpha (i j : Fin 5) (c : Fin 4) := ArcGeometry.arc (2*F.R c) (dist (F.p i) (F.p j))
noncomputable def theta (i j k : Fin 5) := angle (F.p j) (F.p i) (F.p k) / π

theorem scale_pos : 0 < F.scale := by
  rw [scale,edgeSq_eq]
  exact sq_pos_of_pos (dist_pos.mpr (F.p.injective.ne (by decide)))

theorem d01 : F.d 0 1 = 1 := div_self F.scale_pos.ne'

theorem d_pos {i j : Fin 5} (h : i ≠ j) : 0 < F.d i j := by
  unfold d; rw [edgeSq_eq]
  exact div_pos (sq_pos_of_pos (dist_pos.mpr (F.p.injective.ne h.symm))) F.scale_pos

theorem r_increasing : StrictMono F.r := by
  intro i j hij; unfold r
  exact (div_lt_div_iff_of_pos_right F.scale_pos).mpr
    ((sq_lt_sq₀ (F.pos i).le (F.pos j).le).mpr (F.R.strictMono hij))

theorem chord {i j k : Fin 5} {c : Fin 4} (h : F.Hits i j k c) : F.d i j ≤ 4*F.r c := by
  obtain ⟨s,a,b,_,hr⟩ := h
  have H := OrderGeometry.chord_bound a b
  rw [hr] at H
  unfold d r; rw [← mul_div_assoc]
  exact (div_le_div_iff_of_pos_right F.scale_pos).mpr H

end Frame
#print axioms frame_of_deletion
end Erdos831.RankedPlane
