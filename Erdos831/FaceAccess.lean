module

public import Erdos831.RankReindex

@[expose] public section
namespace Erdos831.RankedPlane

def faceKey (a b c : Fin 5) := (1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val)
def faceIndex (a b c : Fin 5) : Fin 10 := Fin.ofNat 10 ((List.finRange 10).findIdx fun i =>
  let t := faces i; faceKey t.1 t.2.1 t.2.2 = faceKey a b c)

def named (c : List Nat) (i : Fin 4) := Fin.ofNat 4 c[i.val]!
theorem named_injective (c : List Nat) (hc : c ∈ Laurent.perms 4) : Function.Injective (named c) := by
  intro i j eq
  have hi := (perm_bounds c hc).2 i
  have hj := (perm_bounds c hc).2 j
  have E := congrArg Fin.val eq
  simp only [named,Fin.ofNat,Nat.mod_eq_of_lt hi.1,Nat.mod_eq_of_lt hj.1] at E
  exact not_not.mp (fun ne => hi.2 j ne E)

noncomputable def tablePerm (p : Fin 5 → Fin 5) (h : ∀ i j : Fin 5, i≠j → p i≠p j) : Equiv.Perm (Fin 5) :=
  let inj : Function.Injective p := fun i j e => not_not.mp (fun ne => h i j ne e)
  Equiv.ofBijective p ⟨inj,Finite.surjective_of_injective inj⟩

theorem face_access (F : Frame) {w : List Nat} (H : Fits F w) {a b c : Fin 5}
    (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    F.Hits a b c (Fin.ofNat 4 w[(faceIndex a b c).val]!) := by
  let t := faceIndex a b c
  obtain ⟨s,A,B,C,R⟩ := H t
  have members (x y z : Fin 5) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
      let f := faces (faceIndex x y z)
      [x,y,z].all (fun j => [f.1,f.2.1,f.2.2].contains j) := by
    have check : (List.finRange 5).all (fun i => (List.finRange 5).all fun j =>
      (List.finRange 5).all fun k =>
        i==j || i==k || j==k ||
        (let f := faces (faceIndex i j k); [i,j,k].all fun a => [f.1,f.2.1,f.2.2].contains a)) := by decide +kernel
    have hx := List.all_eq_true.mp check x (List.mem_finRange _)
    have hy := List.all_eq_true.mp hx y (List.mem_finRange _)
    simpa only [beq_eq_false_iff_ne.mpr xy,beq_eq_false_iff_ne.mpr xz,beq_eq_false_iff_ne.mpr yz,
      Bool.false_or] using List.all_eq_true.mp hy z (List.mem_finRange _)
  have h := members a b c ab ac bc
  have each (i : Fin 5) (hi : i ∈ [a,b,c]) : F.p i ∈ s := by
    have hv := List.all_eq_true.mp h i hi
    change [(faces t).1,(faces t).2.1,(faces t).2.2].contains i = true at hv
    simp only [List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl <;> assumption
  exact ⟨s,each _ (by simp),each _ (by simp),each _ (by simp),R⟩

theorem fits_surjective (F : Frame) {w : List Nat} (len : w.length=10)
    (bound : ∀ x∈w,x<4) (H : Fits F w) : Function.Surjective (fun i : Fin 10 => Fin.ofNat 4 w[i.val]!) := by
  have hs := all_ranks F ((fits_iff len bound).mp H)
  intro a
  obtain ⟨i,eq⟩ := hs a
  refine ⟨i,?_⟩
  have hi : i.val < w.length := by simpa [len] using i.isLt
  have hb : w[i.val]! < 4 := by rw [getElem!_pos w i.val hi]; exact bound _ (List.getElem_mem hi)
  apply Fin.ext
  have e := congrArg Fin.val eq
  simpa only [digit,pack_digit w bound i.val hi,Fin.ofNat,Nat.mod_eq_of_lt hb] using e

end Erdos831.RankedPlane
