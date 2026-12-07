module

public import Erdos831.FramePatterns
public import Erdos831.SixJoin.Result

@[expose] public section

open EuclideanGeometry
namespace Erdos831.RankedPlane

abbrev Word := Fin 10 → Fin 4
def faces : Fin 10 → Fin 5 × Fin 5 × Fin 5 :=
  ![(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4),(0,3,4),(1,2,3),(1,2,4),(1,3,4),(2,3,4)]
def digit (n : Nat) (t : Fin 10) : Fin 4 := ⟨n/4^t.val%4,Nat.mod_lt _ (by decide)⟩
def Realizes (F : Frame) (n : Nat) := ∀ i : Fin 10,
  F.Hits (faces i).1 (faces i).2.1 (faces i).2.2 (digit n i)
def Excluded (n : Nat) := ∀ F : Frame, ¬ Realizes F n

theorem realized_code (F : Frame) : ∃ n < 4^10, Realizes F n := by
  have D : ∀ i : Fin 10, (faces i).1 ≠ (faces i).2.1 ∧ (faces i).2.1 ≠ (faces i).2.2 ∧
      (faces i).1 ≠ (faces i).2.2 := by decide +kernel
  choose w H using fun i => F.has_rank (D i).1 (D i).2.1 (D i).2.2
  let k := finFunctionFinEquiv w
  refine ⟨k.val,k.isLt,?_⟩
  intro i
  have eq : digit k.val i = w i :=
    congrFun (finFunctionFinEquiv.symm_apply_apply w) i
  rw [eq]; exact H i

theorem hits_from_word (F : Frame) {n : Nat} (h : Realizes F n) {a b c : Fin 5} (ab : a≠b)
    (ac : a≠c) (bc : b≠c) : ∃ i : Fin 10, F.Hits a b c (digit n i) := by
  have cover : ∀ a b c : Fin 5, a≠b → a≠c → b≠c → ∃ i : Fin 10,
      let x := (faces i).1; let y := (faces i).2.1; let z := (faces i).2.2
      (a=x ∧ b=y ∧ c=z) ∨ (a=x ∧ b=z ∧ c=y) ∨ (a=y ∧ b=x ∧ c=z) ∨
      (a=y ∧ b=z ∧ c=x) ∨ (a=z ∧ b=x ∧ c=y) ∨ (a=z ∧ b=y ∧ c=x) := by
    intro a b c ab ac bc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> first
    | contradiction
    | exact ⟨0,by decide⟩
    | exact ⟨1,by decide⟩
    | exact ⟨2,by decide⟩
    | exact ⟨3,by decide⟩
    | exact ⟨4,by decide⟩
    | exact ⟨5,by decide⟩
    | exact ⟨6,by decide⟩
    | exact ⟨7,by decide⟩
    | exact ⟨8,by decide⟩
    | exact ⟨9,by decide⟩
  obtain ⟨i,H⟩ := cover _ _ _ ab ac bc
  have A := h i
  obtain ⟨s,X,Y,Z,R⟩ := A
  use i
  rcases H with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    exact ⟨s,by assumption,by assumption,by assumption,R⟩

/-- The ten geometric triples use all four ordered ranks in any realized word. -/
theorem all_ranks (F : Frame) {n : Nat} (h : Realizes F n) : Function.Surjective (digit n) := by
  classical
  let P := Finset.univ.map F.p
  have peq : (P : Set ℝ²) = Set.range F.p := by simp [P]
  have card : P.card = 5 := by simp [P]
  have lb := Erdos831.five_point_minimum P card (peq ▸ F.general)
  have sub : circleRadii (P : Set ℝ²) ⊆ F.R '' (Set.range (digit n)) := by
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨a,b,c,A,B,C,ab,ac,bc⟩ := (Set.two_lt_ncard_iff (P.finite_toSet.subset (fun _ h => h.1))).mp hs
    obtain ⟨i,rfl⟩ := peq ▸ A.1
    obtain ⟨j,rfl⟩ := peq ▸ B.1
    obtain ⟨k,rfl⟩ := peq ▸ C.1
    obtain ⟨u,t,ta,tb,tc,tr⟩ := hits_from_word F h (fun e => ab (congrArg F.p e))
      (fun e => ac (congrArg F.p e)) (fun e => bc (congrArg F.p e))
    have e : t=s := by
      by_contra ne
      rcases eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two (by simp : Module.finrank ℝ ℝ²=2)
        ne ab ta tb tc A.2 B.2 C.2 with x|x
      · exact ac x.symm
      · exact bc x.symm
    exact ⟨_,Set.mem_range_self u,tr.symm.trans (congrArg Sphere.radius e)⟩
  have upper := Set.ncard_le_ncard sub ((Set.finite_range (digit n)).image F.R)
  have lower : 4 ≤ (Set.range (digit n)).ncard := by
    rw [Set.ncard_image_of_injective _ F.R.injective] at upper
    exact lb.trans upper
  have eq := Set.eq_of_subset_of_ncard_le (Set.subset_univ (Set.range (digit n)))
    (show (Set.univ : Set (Fin 4)).ncard ≤ _ by simpa using lower) Set.finite_univ
  exact Set.range_eq_univ.mp eq

end Erdos831.RankedPlane
