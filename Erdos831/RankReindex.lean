module

public import Erdos831.OrbitFour

@[expose] public section
namespace Erdos831.RankedPlane
open Join Laurent

def Fits (F : Frame) (w : List Nat) : Prop := ∀ i : Fin 10,
  F.Hits (faces i).1 (faces i).2.1 (faces i).2.2 (Fin.ofNat 4 w[i.val]!)

theorem pack_digit (l : List Nat) (digits : ∀ a∈l, a<4) (i : Nat) (hi : i<l.length) :
    pack4 l / 4^i % 4 = l[i]! := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    have ha := digits a (by simp)
    have recur := ih (fun x hx => digits _ (by simp [hx]))
    cases i with
    | zero => simp [pack4,Nat.add_mod,Nat.mod_eq_of_lt ha]
    | succ i =>
      have step : pack4 (a::l)/4 = pack4 l := by change (a+4*pack4 l)/4 = pack4 l; omega
      rw [Nat.pow_succ',←Nat.div_div_eq_div_mul,step,recur i (by simpa using hi)]
      simp

theorem fits_iff {F : Frame} {w : List Nat} (len : w.length=10) (bound : ∀ x∈w,x<4) :
    Fits F w ↔ Realizes F (pack4 w) := by
  have e (i : Fin 10) : digit (pack4 w) i = Fin.ofNat 4 w[i.val]! := by
    have h : i.val < w.length := by simpa only [len] using i.isLt
    have hl : w[i.val]! < 4 := by rw [getElem!_pos w i.val h]; exact bound _ (List.getElem_mem h)
    apply Fin.ext
    change pack4 w / 4^i.val % 4 = w[i.val]! % 4
    rw [Nat.mod_eq_of_lt hl]; exact pack_digit w bound i h
  unfold Realizes Fits
  simp only [e]

theorem face_list (i : Fin 10) :
    Laurent.triples[i.val]! = [(faces i).1.val,(faces i).2.1.val,(faces i).2.2.val] := by
  fin_cases i <;> rfl

theorem perm_bounds (c : List Nat) (hc : c ∈ perms 4) :
    c.length=4 ∧ ∀ i : Fin 4, c[i.val]!<4 ∧
      ∀ j : Fin 4, i≠j → c[i.val]!≠c[j.val]! := by
  let test (c : List Nat) := c.length=4 ∧ ∀ i : Fin 4, c[i.val]!<4 ∧
      ∀ j : Fin 4, i≠j → c[i.val]!≠c[j.val]!
  have h : (perms 4).all (fun c => decide (test c)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hc)

theorem renamed_lt (c : List Nat) (hc : c ∈ perms 4) (w : List Nat) : ∀ a∈renamed w c,a<4 := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  by_cases H : i<c.length
  · exact ((perm_bounds c hc).2 ⟨i,(perm_bounds c hc).1 ▸ H⟩).1
  · rw [getElem!_neg c i H]; decide

theorem reindex_fits (F : Frame) {w p c : List Nat} (hp : p ∈ perms 5)
    (hc : c ∈ perms 4) (wlen : w.length=10) {n : Nat}
    (eq : pack4 (renamed (moved w (permTriples p)) c)=n) (h : Realizes F n) :
    ∃ F' : Frame, Set.range F'.p = Set.range F.p ∧ F'.R = F.R ∧ Fits F' (renamed w c) := by
  let perm := permTriples p
  have pl : perm.length=10 := by simp [perm,permTriples,triples]
  let ws := renamed (moved w perm) c
  have length : ws.length=10 := by simpa [ws,renamed,moved] using pl
  have fit : Fits F ws := (fits_iff length (renamed_lt c hc _)).mpr (eq ▸ h)
  have verified : (perms 5).all (fun p => decide (relabelOK p)) := by decide +kernel
  have spec := of_decide_eq_true (List.all_eq_true.mp verified _ hp)
  let vi (i : Fin 5) : Fin 5 := ⟨p.idxOf i.val,(spec.1 i).1⟩
  have vinj : Function.Injective vi := by
    intro a b e
    apply Fin.ext
    have h := congrArg (fun i : Fin 5 => p[i.val]!) e
    exact (spec.1 a).2.symm.trans (h.trans (spec.1 b).2)
  let v := Equiv.ofBijective vi ⟨vinj,Finite.surjective_of_injective vinj⟩
  refine ⟨F.reindex v,?_,rfl,?_⟩
  · change Set.range (F.p ∘ v) = Set.range F.p
    rw [EquivLike.range_comp]
  intro i
  let j : Fin 10 := ⟨perm.idxOf i.val,(spec.2 i).1⟩
  obtain ⟨s,A,B,C,R⟩ := fit j
  have member (a : Fin 5) (ha : a.val ∈ triples[i.val]!) : F.p (vi a) ∈ s := by
    have H := (spec.2 i).2.2 a ha
    change (vi a).val ∈ triples[j.val]! at H
    rw [face_list] at H
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    rcases H with e|e|e
    · exact (Fin.ext e) ▸ A
    · exact (Fin.ext e) ▸ B
    · exact (Fin.ext e) ▸ C
  have val : ws[j.val]! = (renamed w c)[i.val]! := by
    have idx : perm[j.val]! = i.val := (spec.2 i).2.1
    have hj : j.val < perm.length := by simpa only [pl] using j.isLt
    have hi : i.val < w.length := by simpa only [wlen] using i.isLt
    unfold ws renamed moved
    rw [getElem!_pos _ _ (by simp only [List.length_map]; exact hj),
      getElem!_pos (w.map fun k => c[k]!) i.val (by simp only [List.length_map]; exact hi)]
    simp only [List.getElem_map]
    rw [getElem!_pos perm j.val hj] at idx
    exact congrArg (fun k : Nat => c[w[k]!]!) idx |>.trans (by rw [getElem!_pos w i.val hi])
  rw [val] at R
  refine ⟨s,member _ ?_,member _ ?_,member _ ?_,R⟩ <;> rw [face_list] <;> simp

theorem mapped_rename {w p c : List Nat} (hp : p∈perms 5) (wl : w.length=10) :
    renamed (moved w (permTriples p)) c = moved (renamed w c) (permTriples p) := by
  have test : (perms 5).all (fun p => (permTriples p).all (·<10)) := by decide +kernel
  apply List.ext_getElem
  · simp [renamed,moved]
  · intro i h h'
    have hi : i < (permTriples p).length := by simpa [renamed,moved] using h
    have bound : (permTriples p)[i] < w.length := by
      rw [wl]
      exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp test _ hp) _ (List.getElem_mem hi))
    simp only [renamed,moved,List.getElem_map]
    rw [getElem!_pos (w.map fun k => c[k]!) _ (by simpa only [List.length_map] using bound),List.getElem_map,getElem!_pos w _ bound]

end Erdos831.RankedPlane
