module

public import Erdos831.Directions
public import Erdos831.DirectionExclusions

@[expose] public section

open EuclideanGeometry
namespace Erdos831.Laurent

/-- Only the first five point indices and the first ten triangle indices are used. -/
structure Labelled (word : List Nat) where
  p : Nat → ℝ²
  inj : ∀ i j, i < 5 → j < 5 → i ≠ j → p i ≠ p j
  noncol : ∀ i j k, i < 5 → j < 5 → k < 5 → i ≠ j → i ≠ k → j ≠ k →
    ¬ Collinear ℝ {p i,p j,p k}
  noncyc : ∀ i j k l, i < 5 → j < 5 → k < 5 → l < 5 →
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → ¬ Cospherical {p i,p j,p k,p l}
  sphere : Nat → Sphere ℝ²
  mem : ∀ i v, i < 10 → v ∈ triples[i]! → p v ∈ sphere i
  radii : ∀ i j, i < 10 → j < 10 → word[i]! = word[j]! → (sphere i).radius = (sphere j).radius

noncomputable def mon (t : Fin 9 → ℂ) (x : V) := ∏ i, t i ^ x i

theorem mon_evaluation (t : Fin 9 → ℂ) (hn : ∀ i, t i ≠ 0) : Evaluation (mon t) where
  zero := by simp [mon]
  add a b := by simp [mon,zpow_add₀,hn,Finset.prod_mul_distrib]
  scale k a := by
    simp only [mon,Pi.smul_apply,smul_eq_mul,← Finset.prod_zpow]
    apply Finset.prod_congr rfl
    intro i _
    rw [mul_comm,zpow_mul]

theorem mon_sub {t : Fin 9 → ℂ} (hn : ∀ i, t i ≠ 0) (a b : V) :
    mon t (a-b) = mon t a / mon t b := by
  simp [mon,zpow_sub₀,hn,Finset.prod_div_distrib]

noncomputable def normSlope (p : Nat → ℝ²) (i j : Nat) :=
  Direction.slope (p i) (p j) / Direction.slope (p 0) (p 1)
noncomputable def baseSlopes (p : Nat → ℝ²) (i : Fin 9) : ℂ :=
  let e := edges[i.val+1]!
  normSlope p e.1 e.2

theorem mon_single (t : Fin 9 → ℂ) (k : Fin 9) :
    mon t (fun i => if k = i then 1 else 0) = t k := by
  simp [mon,apply_ite]

theorem mon_edge {word : List Nat} (L : Labelled word) {i j : Nat}
    (hi : i < 5) (hj : j < 5) (ij : i ≠ j) :
    mon (baseSlopes L.p) (edge i j) = normSlope L.p i j := by
  have hs : normSlope L.p 0 1 = 1 := div_self (Direction.slope_ne (L.inj _ _ (by decide) (by decide) (by decide)))
  have swap (a b : Nat) : normSlope L.p a b = normSlope L.p b a := by
    unfold normSlope; rw [Direction.slope_comm (L.p a) (L.p b)]
  have sorted (a b : Fin 5) (hab : a < b) :
      mon (baseSlopes L.p) (edge a b) = normSlope L.p a b := by
    fin_cases a <;> fin_cases b <;> first
      | exact False.elim ((by decide +revert : ¬ _) hab)
      | solve
        | norm_num [mon,Fin.prod_univ_succ,edge,edges,baseSlopes,hs]
  rcases lt_or_gt_of_ne ij with h | h
  · exact sorted ⟨i,hi⟩ ⟨j,hj⟩ h
  · rw [swap i j]
    have eq : edge i j = edge j i := by unfold edge; rw [min_comm i j,max_comm i j]
    rw [eq]
    exact sorted ⟨j,hj⟩ ⟨i,hi⟩ h
theorem base_ne {word} (L : Labelled word) (i : Fin 9) : baseSlopes L.p i ≠ 0 := by
  fin_cases i <;> apply div_ne_zero <;> apply Direction.slope_ne <;> apply L.inj <;> decide

set_option maxHeartbeats 1000000 in
theorem guard_valid {word} (L : Labelled word) {v} (hv : v ∈ guardRows) :
    mon (baseSlopes L.p) v ≠ 1 := by
  have h0 : Direction.slope (L.p 0) (L.p 1) ≠ 0 := Direction.slope_ne (L.inj _ _ (by decide) (by decide) (by decide))
  have tri (a b c : Nat) (ha : a<5) (hb : b<5) (hc : c<5)
      (ab : a≠b) (ac : a≠c) (bc : b≠c) :
      mon (baseSlopes L.p) (edge a b-edge a c) ≠ 1 := by
    rw [mon_sub (base_ne L),mon_edge L ha hb ab,mon_edge L ha hc ac]
    have hu := Direction.slope_ne (L.inj a c ha hc ac)
    have hg := Direction.slope_guard (L.inj a b ha hb ab) (L.inj a c ha hc ac)
      (det_ne_of_not_collinear (L.noncol _ _ _ ha hb hc ab ac bc))
    unfold normSlope
    intro h
    apply hg
    field_simp [h0,hu] at h
    exact h
  have quad (a b c d : Nat) (ha : a<5) (hb : b<5) (hc : c<5) (hd : d<5)
      (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) :
      mon (baseSlopes L.p) (edge a c+edge b d-edge a d-edge b c) ≠ 1 := by
    simp only [mon_sub (base_ne L),(mon_evaluation _ (base_ne L)).add,mon_edge L ha hc ac,
      mon_edge L hb hd bd,mon_edge L ha hd ad,mon_edge L hb hc bc,normSlope]
    have ad' := Direction.slope_ne (L.inj a d ha hd ad)
    have bc' := Direction.slope_ne (L.inj b c hb hc bc)
    intro h
    apply Direction.circle_guard (L.inj a c ha hc ac) (L.inj a d ha hd ad) (L.inj b c hb hc bc)
      (L.inj b d hb hd bd) (incircle_ne (L.noncol _ _ _ ha hb hc ab ac bc)
      (L.noncyc _ _ _ _ ha hb hc hd ab ac ad bc bd cd))
    field_simp [h0,ad',bc'] at h
    linear_combination h
  change v ∈ _ at hv
  have cases : v ∈ guardRows → v ∈ (triples.flatMap fun
      | [i,j,k] => [edge i j-edge i k,edge j i-edge j k,edge k i-edge k j]
      | _ => []) ∨ v ∈ (quads.filterMap fun
      | [i,j,k,l] => some (edge i k+edge j l-edge i l-edge j k)
      | _ => none) := List.mem_append.mp
  rcases cases hv with h | h
  · obtain ⟨t,ht,hv⟩ := List.mem_flatMap.mp h
    simp only [triples,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    all_goals rcases hv with rfl | rfl | rfl
    all_goals apply tri <;> decide
  · obtain ⟨t,ht,hv⟩ := List.mem_filterMap.mp h
    simp only [quads,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Option.some.injEq] at hv
    all_goals subst v
    all_goals apply quad <;> decide

theorem chord_spec (c : ChordPair) (h : c ∈ chordPairs) :
    c.i < 10 ∧ c.j < 10 ∧ c.p < 5 ∧ c.q < 5 ∧ c.r < 5 ∧ c.s < 5 ∧
    c.p ≠ c.q ∧ c.p ≠ c.r ∧ c.p ≠ c.s ∧ c.q ≠ c.r ∧ c.q ≠ c.s ∧ c.r ≠ c.s ∧
    c.p ∈ triples[c.i]! ∧ c.q ∈ triples[c.i]! ∧ c.r ∈ triples[c.i]! ∧
    c.p ∈ triples[c.j]! ∧ c.q ∈ triples[c.j]! ∧ c.s ∈ triples[c.j]! := by
  have H : chordPairs.all (fun c => decide (c.i < 10 ∧ c.j < 10 ∧
    c.p < 5 ∧ c.q < 5 ∧ c.r < 5 ∧ c.s < 5 ∧ c.p ≠ c.q ∧ c.p ≠ c.r ∧ c.p ≠ c.s ∧
    c.q ≠ c.r ∧ c.q ≠ c.s ∧ c.r ≠ c.s ∧
    c.p ∈ triples[c.i]! ∧ c.q ∈ triples[c.i]! ∧ c.r ∈ triples[c.i]! ∧
    c.p ∈ triples[c.j]! ∧ c.q ∈ triples[c.j]! ∧ c.s ∈ triples[c.j]!)) = true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp H) _ h)

theorem relations_valid {word} (L : Labelled word) (r : Rel) (hr : r ∈ wordRows word) :
    Holds (mon (baseSlopes L.p)) r := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  obtain ⟨hpair,he⟩ := List.mem_filter.mp hc
  have same := beq_iff_eq.mp he
  obtain ⟨hi,hj,hp,hq,hr,hs,pq,pr,ps,qr,qs,rs,pii,qi,ri,pj,qj,sj⟩ := chord_spec _ hpair
  have nz₀ := Direction.slope_ne (L.inj 0 1 (by decide) (by decide) (by decide))
  have nz₁ := Direction.slope_ne (L.inj _ _ hq hr qr)
  have nz₂ := Direction.slope_ne (L.inj _ _ hq hs qs)
  have h := Direction.reflection (L.inj _ _ hp hq pq) (L.inj _ _ hp hr pr) (L.inj _ _ hq hr qr)
    (L.inj _ _ hp hs ps) (L.inj _ _ hq hs qs) (L.mem _ _ hi pii) (L.mem _ _ hi qi) (L.mem _ _ hi ri)
    (L.mem _ _ hj pj) (L.mem _ _ hj qj) (L.mem _ _ hj sj) (L.radii _ _ hi hj same)
    (incircle_ne (L.noncol _ _ _ hp hq hr pq pr qr) (L.noncyc _ _ _ _ hp hq hr hs pq pr ps qr qs rs))
  change mon _ (edge c.p c.r+edge c.p c.s-edge c.q c.r-edge c.q c.s) = 1
  simp only [mon_sub (base_ne L),(mon_evaluation _ (base_ne L)).add,mon_edge L hp hr pr,
    mon_edge L hp hs ps,mon_edge L hq hr qr,mon_edge L hq hs qs,normSlope]
  field_simp [nz₀,nz₁,nz₂]
  linear_combination h

theorem impossible_toric_word {word : List Nat} (hw : word ∈ toricCases.map Prod.fst) :
    ¬ Nonempty (Labelled word) := by
  rintro ⟨L⟩
  exact toric_exclusion hw (mon_evaluation _ (base_ne L)) (fun _ => guard_valid L) (relations_valid L)
#print axioms impossible_toric_word

end Erdos831.Laurent
