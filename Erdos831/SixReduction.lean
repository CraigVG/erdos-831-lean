module

public import Erdos831.SixDeletionJoin

@[expose] public section
open EuclideanGeometry
open scoped Classical
namespace Erdos831.RankedPlane

private def OnTriangle (R : Fin 4 ↪o ℝ) (a b c : ℝ²) (r : Fin 4) :=
  ∃ s : Sphere ℝ², a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ s.radius = R r

/-- Use a single rank assignment on physical triples, independent of the
particular deletion in which the triple is evaluated. -/
private noncomputable def triangleRank (R : Fin 4 ↪o ℝ) (a b c : ℝ²) : Fin 4 :=
  if h : ∃ i, OnTriangle R a b c i then h.choose else 0

private theorem hits_chosen (F : Frame) {i j k : Fin 5} (ij : i≠j) (jk : j≠k) (ik : i≠k) :
    F.Hits i j k (triangleRank F.R (F.p i) (F.p j) (F.p k)) := by
  have h : ∃ a, OnTriangle F.R (F.p i) (F.p j) (F.p k) a := F.has_rank ij jk ik
  unfold triangleRank
  rw [dif_pos h]
  exact h.choose_spec

private noncomputable def colors (F : Frame) (i : Fin 10) : Fin 4 :=
  let f := faces i; triangleRank F.R (F.p f.1) (F.p f.2.1) (F.p f.2.2)
private noncomputable def code (F : Frame) := (finFunctionFinEquiv (colors F)).val

private theorem code_hit (F : Frame) : Realizes F (code F) := by
  have D : ∀ i : Fin 10, (faces i).1 ≠ (faces i).2.1 ∧ (faces i).2.1 ≠ (faces i).2.2 ∧
      (faces i).1 ≠ (faces i).2.2 := by decide +kernel
  intro i
  have eq : digit (code F) i = colors F i := congrFun (finFunctionFinEquiv.symm_apply_apply (colors F)) i
  rw [eq]
  exact hits_chosen F (D i).1 (D i).2.1 (D i).2.2

private theorem raw_colors (F : Frame) :
    unpack4 (code F) = List.ofFn fun i => (colors F i).val := by
  apply congrArg List.ofFn
  funext i
  exact congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply (colors F)) i)

private def sliceFrame {Q : Finset ℝ²} (g : InGeneralPosition (Q : Set ℝ²))
    (x : Fin 6 ↪ ℝ²) (mem : ∀ i, x i ∈ Q) (R : Fin 4 ↪o ℝ)
    (pos : ∀i,0<R i) (supports : circleRadii (Q : Set ℝ²) ⊆ Set.range R) (d : Fin 6) : Frame := by
  classical
  let p := d.succAboveEmb.trans x
  let P := Finset.univ.map p
  have peq : (P : Set ℝ²) = Set.range p := by simp [P]
  have sub : P ⊆ Q := by
    intro a ha
    change a ∈ (P : Set ℝ²) at ha
    obtain ⟨j,rfl⟩ := peq ▸ ha
    exact mem _
  exact ⟨p,R,pos,peq ▸ generalPosition_subset sub g,(peq ▸ circleRadii_mono_finset sub).trans supports⟩

/-- Once the ordered five-point classification is certified, the deletion
join applies to the upstream minimum over six-point configurations. -/
theorem six_of_local (localData : ∀ F n, n < 4^10 → Realizes F n → LocalData F n) : 5 ≤ Erdos831.h 6 := by
  classical
  let S := {k : ℕ | ∃ P : Finset ℝ², P.card=6 ∧ InGeneralPosition (P : Set ℝ²) ∧ numRadii (P : Set ℝ²)=k}
  by_contra! small
  have ne : S.Nonempty := by
    exact ⟨_,_,Erdos831.Six.properties.1,Erdos831.Six.properties.2.1,rfl⟩
  obtain ⟨Q,qcard,g,eq⟩ := Nat.sInf_mem ne
  change sInf S < 5 at small
  have few : numRadii (Q : Set ℝ²) ≤ 4 := by omega
  obtain ⟨P,sub,pcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ Q.card by omega)
  obtain ⟨G,GP,GR⟩ := frame_of_deletion sub g pcard few
  obtain ⟨⟨F,FG,FR,a,ha,fit⟩,_⟩ := localData G (code G) (finFunctionFinEquiv (colors G)).isLt (code_hit G)
  have psub : ¬ Q ⊆ P := fun h => by have := Finset.card_le_card h; omega
  obtain ⟨q,hq,qp⟩ := Finset.not_subset.mp psub
  have outside (i : Fin 5) : F.p i ≠ q := by
    intro e
    apply qp
    have h := Set.mem_range_self (f := (⇑F.p)) i
    rwa [FG,GP,e] at h
  let f : Fin 6 → ℝ² := Fin.lastCases q F.p
  have lastEq : f (Fin.last 5) = q := Fin.lastCases_last
  have oldEq (j : Fin 5) : f j.castSucc = F.p j := Fin.lastCases_castSucc j
  have inj : Function.Injective f := by
    intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact fun _ => rfl
      | cast j => exact fun h => False.elim (outside j ((oldEq j).symm.trans (h.symm.trans lastEq)))
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact fun h => False.elim (outside i ((oldEq i).symm.trans (h.trans lastEq)))
      | cast j => exact fun h => congrArg Fin.castSucc (F.p.injective (by simpa [f] using h))
  let x : Fin 6 ↪ ℝ² := ⟨f,inj⟩
  have xm (i : Fin 6) : x i ∈ Q := by
    induction i using Fin.lastCases with
    | last => exact hq
    | cast j =>
      have h := Set.mem_range_self (f := (⇑F.p)) j
      rw [FG,GP] at h
      change f j.castSucc ∈ Q
      rw [oldEq]; exact sub h
  let r : Ranks6 := fun i j k => triangleRank F.R (x i) (x j) (x k)
  have al : a.length=10 := by
    have check : Join.inputs.all (fun l => decide (l.length=10)) := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp check _ ha)
  have digits : ∀i∈a,i<4 := by
    have check : Join.inputs.all (fun l => l.all fun k => decide (k<4)) := by decide +kernel
    exact fun i hi => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check _ ha) _ hi)
  have first : deletionWord r 5 = a := by
    apply List.ext_getElem
    · simp [deletionWord,al]
    · intro i hi ha'
      let t : Fin 10 := ⟨i,by simpa only [deletionWord,List.length_ofFn] using hi⟩
      have D : ∀ j : Fin 10, (faces j).1 ≠ (faces j).2.1 ∧ (faces j).2.1 ≠ (faces j).2.2 ∧
          (faces j).1 ≠ (faces j).2.2 := by decide +kernel
      have ident := F.rank_unique (D t).1 (D t).2.2 (D t).2.1 (hits_chosen F (D t).1 (D t).2.1 (D t).2.2) (fit t)
      have ht := congrArg Fin.val ident
      have hb := digits _ (List.getElem_mem ha')
      change (triangleRank F.R (F.p (faces t).1) (F.p (faces t).2.1) (F.p (faces t).2.2)).val = a[i]! % 4 at ht
      rw [getElem!_pos a i ha',Nat.mod_eq_of_lt hb] at ht
      unfold deletionWord
      refine (List.getElem_ofFn _).trans ?_
      change (triangleRank F.R (f ((5:Fin 6).succAbove (faces t).1))
        (f ((5:Fin 6).succAbove (faces t).2.1)) (f ((5:Fin 6).succAbove (faces t).2.2))).val = a[i]
      have skip (k : Fin 5) : (5:Fin 6).succAbove k = k.castSucc := by fin_cases k <;> rfl
      simp only [skip,f,Fin.lastCases_castSucc]
      exact ht
  apply impossible_join r (first ▸ ha)
  intro d
  let D := sliceFrame g x xm F.R F.pos (FR ▸ GR ▸ Set.Subset.rfl) d.castSucc
  have loc := (localData D (code D) (finFunctionFinEquiv (colors D)).isLt (code_hit D)).2
  rw [raw_colors] at loc
  exact loc

#print axioms six_of_local
end Erdos831.RankedPlane
