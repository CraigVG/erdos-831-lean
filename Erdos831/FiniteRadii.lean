module

public import Erdos831.Witness

@[expose] public section

open EuclideanGeometry
namespace Erdos831

/-- A finite input has a finite radius set. This is needed to use the upstream
natural-valued cardinality in a lower bound. -/
theorem finite_circleRadii (P : Finset ℝ²) : (circleRadii (P : Set ℝ²)).Finite := by
  classical
  let good := {s : Sphere ℝ² | 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}
  let hits (s : Sphere ℝ²) : Finset ℝ² := P.filter (· ∈ s)
  have inj : Set.InjOn hits good := by
    intro s hs t _ hst
    by_contra ne
    obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := (Set.two_lt_ncard_iff
      (P.finite_toSet.subset fun _ h => h.1)).mp hs
    have common {p : ℝ²} (hp : p ∈ P ∧ p ∈ s) : p ∈ t := by
      have him : p ∈ hits s := Finset.mem_filter.mpr hp
      rw [hst] at him
      exact (Finset.mem_filter.mp him).2
    rcases eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two (by simp : Module.finrank ℝ ℝ² = 2)
      ne ab ha.2 hb.2 hc.2 (common ha) (common hb) (common hc) with h | h
    · exact ac h.symm
    · exact bc h.symm
  have hf : good.Finite := Set.Finite.of_finite_image
    (P.powerset.finite_toSet.subset (by
      rintro _ ⟨s,_,rfl⟩
      exact Finset.mem_powerset.mpr (Finset.filter_subset _ _))) inj
  exact hf.image Sphere.radius

/-- A bound on numRadii supplies actual names for the radii. -/
theorem radius_coloring (P : Finset ℝ²) {k : ℕ} (hk : numRadii (P : Set ℝ²) ≤ k) :
    Nonempty (circleRadii (P : Set ℝ²) ↪ Fin k) := by
  classical
  haveI := (finite_circleRadii P).fintype
  apply Function.Embedding.nonempty_of_card_le
  simpa only [numRadii,Set.ncard_eq_toFinset_card',Set.toFinset_card,Fintype.card_fin] using hk

end Erdos831
