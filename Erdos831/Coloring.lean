module

public import Erdos831.Labelled
public import Erdos831.FiniteRadii
public import Erdos831.Chord
public import Erdos831.WordCoverage

@[expose] public section

open EuclideanGeometry
namespace Erdos831.Laurent

theorem name_triangles (P : Finset ℝ²) (gp : InGeneralPosition (P : Set ℝ²)) (card : P.card = 5)
    (few : numRadii (P : Set ℝ²) ≤ 3) :
    ∃ f : Fin 10 → Fin 3, Nonempty (Labelled (List.ofFn fun i => (f i).val)) := by
  classical
  let e := (P.equivFinOfCardEq card).symm
  let p (i : Nat) : ℝ² := e (Fin.ofNat 5 i)
  have inj : ∀ i j, i<5 → j<5 → i≠j → p i ≠ p j := by
    intro i j hi hj hij eq
    apply hij
    have he := e.injective (Subtype.ext eq)
    simpa [Fin.ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using congrArg Fin.val he
  have pm (i : Nat) : p i ∈ P := (e _).property
  have nc (i j k : Nat) (hi : i<5) (hj : j<5) (hk : k<5) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
      ¬ Collinear ℝ {p i,p j,p k} :=
    gp.1 (pm _) (pm _) (pm _) (inj _ _ hi hj ij) (inj _ _ hj hk jk) (inj _ _ hi hk ik)
  have ns (i j k l : Nat) (hi : i<5) (hj : j<5) (hk : k<5) (hl : l<5)
      (ij : i≠j) (ik : i≠k) (il : i≠l) (jk : j≠k) (jl : j≠l) (kl : k≠l) :
      ¬ Cospherical {p i,p j,p k,p l} := by
    apply gp.2
    · intro v hv
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> exact pm _
    · exact Set.ncard_eq_four.mpr ⟨_,_,_,_,inj _ _ hi hj ij,inj _ _ hi hk ik,inj _ _ hi hl il,
        inj _ _ hj hk jk,inj _ _ hj hl jl,inj _ _ hk hl kl,rfl⟩
  have specs : ∀ t : Fin 10, ∃ a b c : Fin 5, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      triples[t.val]! = [a.val,b.val,c.val] := by decide +kernel
  have circles (t : Fin 10) : ∃ s : Sphere ℝ², s.radius ∈ circleRadii (P : Set ℝ²) ∧
      ∀ i ∈ triples[t.val]!, p i ∈ s := by
    obtain ⟨a,b,c,ab,ac,bc,H⟩ := specs t
    have N := nc _ _ _ a.isLt b.isLt c.isLt (Fin.val_ne_of_ne ab) (Fin.val_ne_of_ne ac) (Fin.val_ne_of_ne bc)
    let T : Affine.Triangle ℝ ℝ² := ⟨![p a,p b,p c],affineIndependent_iff_not_collinear_set.mpr N⟩
    have A : p a ∈ T.circumsphere := T.mem_circumsphere 0
    have B : p b ∈ T.circumsphere := T.mem_circumsphere 1
    have C : p c ∈ T.circumsphere := T.mem_circumsphere 2
    refine ⟨T.circumsphere,⟨T.circumsphere,?_,rfl⟩,?_⟩
    · apply (Set.two_lt_ncard_iff (P.finite_toSet.subset fun _ h => h.1)).mpr
      exact ⟨_,_,_,⟨pm _,A⟩,⟨pm _,B⟩,⟨pm _,C⟩,inj _ _ a.isLt b.isLt (Fin.val_ne_of_ne ab),
        inj _ _ a.isLt c.isLt (Fin.val_ne_of_ne ac),inj _ _ b.isLt c.isLt (Fin.val_ne_of_ne bc)⟩
    · rw [H]
      simpa only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using
        And.intro A (And.intro B C)
  choose s sr sm using circles
  obtain ⟨color⟩ := radius_coloring P few
  let f (i : Fin 10) := color ⟨(s i).radius,sr i⟩
  refine ⟨f,⟨⟨p,inj,nc,ns,(fun i => s (Fin.ofNat 10 i)),?_,?_⟩⟩⟩
  · intro i v hi hv
    exact sm _ v (by simpa [Fin.ofNat,Nat.mod_eq_of_lt hi] using hv)
  · intro i j hi hj eq
    have hi' : Fin.ofNat 10 i = ⟨i,hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
    have hj' : Fin.ofNat 10 j = ⟨j,hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
    rw [hi',hj']
    let word := List.ofFn (fun i => (f i).val)
    have idx (t : Fin 10) : word[t.val]! = (f t).val := by
      rw [getElem!_pos word t.val (by simpa only [word,List.length_ofFn] using t.isLt)]
      exact List.getElem_ofFn ..
    have h : f ⟨i,hi⟩ = f ⟨j,hj⟩ := Fin.ext ((idx ⟨i,hi⟩).symm.trans (eq.trans (idx ⟨j,hj⟩)))
    exact congrArg Subtype.val (color.injective h)

theorem sphere_ne {w} (L : Labelled w) {a b c d i j : Nat}
    (ha : a<5) (hb : b<5) (hc : c<5) (hd : d<5)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d)
    (A : L.p a ∈ L.sphere i) (B : L.p b ∈ L.sphere i)
    (C : L.p c ∈ L.sphere i) (D : L.p d ∈ L.sphere j) : L.sphere i ≠ L.sphere j := by
  intro eq
  rw [← eq] at D
  apply L.noncyc _ _ _ _ ha hb hc hd ab ac ad bc bd cd
  apply cospherical_iff_exists_sphere.mpr
  refine ⟨L.sphere i,?_⟩
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact A
  · exact B
  · exact C
  · exact D

private theorem three_on_chord {w} (L : Labelled w) (a b c d e i j k : Nat)
    (valid : a<5 ∧ b<5 ∧ c<5 ∧ d<5 ∧ e<5 ∧ i<10 ∧ j<10 ∧ k<10 ∧
      a≠b ∧ a≠c ∧ a≠d ∧ a≠e ∧ b≠c ∧ b≠d ∧ b≠e ∧ c≠d ∧ c≠e ∧ d≠e ∧
      a ∈ triples[i]! ∧ b ∈ triples[i]! ∧ c ∈ triples[i]! ∧
      a ∈ triples[j]! ∧ b ∈ triples[j]! ∧ d ∈ triples[j]! ∧
      a ∈ triples[k]! ∧ b ∈ triples[k]! ∧ e ∈ triples[k]!) :
    (!(w[i]! == w[j]! && w[j]! == w[k]!)) = true := by
  obtain ⟨ha,hb,hc,hd,he,hi,hj,hk,ab,ac,ad,ae,bc,bd,be,cd,ce,de,ai,bi,ci,aj,bj,dj,ak,bk,ek⟩ := valid
  by_contra hh
  have eqs : w[i]! = w[j]! ∧ w[j]! = w[k]! := by simpa using hh
  have A := L.mem _ _ hi ai
  have B := L.mem _ _ hi bi
  have C := L.mem _ _ hi ci
  have A' := L.mem _ _ hj aj
  have B' := L.mem _ _ hj bj
  have D := L.mem _ _ hj dj
  have E := L.mem _ _ hk ek
  exact LowerFive.chord_rule (L.inj _ _ ha hb ab) A B A' B' (L.mem _ _ hk ak) (L.mem _ _ hk bk)
    (sphere_ne L ha hb hc hd ab ac ad bc bd cd A B C D)
    (sphere_ne L ha hb hc he ab ac ae bc be ce A B C E)
    (sphere_ne L ha hb hd he ab ad ae bd be de A' B' D E)
    (L.radii _ _ hi hj eqs.1) (L.radii _ _ hi hk (eqs.1.trans eqs.2))

theorem labelled_legal {w} (L : Labelled w) : legal w := by
  apply List.all_eq_true.mpr
  intro row h
  have ht : chords = [[0,1,2],[0,3,4],[1,3,5],[2,4,5],[0,6,7],
      [1,6,8],[2,7,8],[3,6,9],[4,7,9],[5,8,9]] := by decide +kernel
  rw [ht] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact three_on_chord L 0 1 2 3 4 0 1 2 (by decide +kernel)
  · exact three_on_chord L 0 2 1 3 4 0 3 4 (by decide +kernel)
  · exact three_on_chord L 0 3 1 2 4 1 3 5 (by decide +kernel)
  · exact three_on_chord L 0 4 1 2 3 2 4 5 (by decide +kernel)
  · exact three_on_chord L 1 2 0 3 4 0 6 7 (by decide +kernel)
  · exact three_on_chord L 1 3 0 2 4 1 6 8 (by decide +kernel)
  · exact three_on_chord L 1 4 0 2 3 2 7 8 (by decide +kernel)
  · exact three_on_chord L 2 3 0 1 4 3 6 9 (by decide +kernel)
  · exact three_on_chord L 2 4 0 1 3 4 7 9 (by decide +kernel)
  · exact three_on_chord L 3 4 0 1 2 5 8 9 (by decide +kernel)

end Erdos831.Laurent
