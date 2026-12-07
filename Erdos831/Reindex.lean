module

public import Erdos831.Coloring

@[expose] public section

namespace Erdos831.Laurent
open EuclideanGeometry

def permTriples (p : List Nat) := triples.map fun t => triples.findIdx fun s =>
  t.all fun i => s.contains p[i]!

private theorem unpack_digit (l : List Nat) (digits : ∀ a ∈ l, a < 3) (i : Nat) (hi : i < l.length) :
    pack l / 3^i % 3 = l[i]! := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    have ha := digits a (by simp)
    have recur :=  ih (fun x hx => digits _ (by simp [hx]))
    cases i with
    | zero => simp [pack,Nat.add_mod,Nat.mod_eq_of_lt ha]
    | succ i =>
      have step : pack (a::l)/3 = pack l := by
        change (a+3*pack l)/3 = pack l
        omega
      rw [Nat.pow_succ',← Nat.div_div_eq_div_mul,step,recur i (by simpa using hi)]
      simp

def relabelOK (p : List Nat) : Prop :=
  (∀ i : Fin 5, p.idxOf i.val < 5 ∧ p[p.idxOf i.val]! = i.val) ∧
  (∀ j : Fin 10, (permTriples p).idxOf j.val < 10 ∧ (permTriples p)[(permTriples p).idxOf j.val]! = j.val ∧
    ∀ v : Fin 5, v.val ∈ triples[j.val]! → p.idxOf v.val ∈ triples[(permTriples p).idxOf j.val]!)
instance (p : List Nat) : Decidable (relabelOK p) := by unfold relabelOK; infer_instance
private theorem relabel_ok (p : List Nat) (hp : p ∈ perms 5) : relabelOK p := by
  have H : (perms 5).all (fun p => decide (relabelOK p)) = true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp H) _ hp)

theorem reindex_labelled {f : Fin 10 → Fin 3} {r : List Nat} (L : Labelled (List.ofFn fun i => (f i).val))
    (hr : (finFunctionFinEquiv f).val ∈ orbit r) : Nonempty (Labelled r) := by
  obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp hr
  obtain ⟨c,hc,eq⟩ := List.mem_map.mp hm
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
  let perm := permTriples p
  change pack (perm.map fun j => c[r[j]!]!) = (finFunctionFinEquiv f).val at eq
  have spec := relabel_ok _ hp
  let vi (i : Nat) := p.idxOf i
  let ti (i : Nat) := perm.idxOf i
  have vb {i : Nat} (h : i<5) : vi i<5 := (spec.1 ⟨i,h⟩).1
  have tb {i : Nat} (h : i<10) : ti i<10 := (spec.2 ⟨i,h⟩).1
  have vi_ne {i j : Nat} (hi : i<5) (hj : j<5) (ne : i≠j) : vi i ≠ vi j := fun e =>
    ne (((spec.1 ⟨i,hi⟩).2.symm.trans (congrArg (fun k => p[k]!) e)).trans (spec.1 ⟨j,hj⟩).2)
  refine ⟨⟨fun i => L.p (vi i),?_,?_,?_,fun i => L.sphere (ti i),?_,?_⟩⟩
  · intro i j hi hj ij; exact L.inj _ _ (vb hi) (vb hj) (vi_ne hi hj ij)
  · intro i j k hi hj hk ij ik jk
    exact L.noncol _ _ _ (vb hi) (vb hj) (vb hk) (vi_ne hi hj ij) (vi_ne hi hk ik) (vi_ne hj hk jk)
  · intro i j k l hi hj hk hl ij ik il jk jl kl
    exact L.noncyc _ _ _ _ (vb hi) (vb hj) (vb hk) (vb hl) (vi_ne hi hj ij) (vi_ne hi hk ik)
      (vi_ne hi hl il) (vi_ne hj hk jk) (vi_ne hj hl jl) (vi_ne hk hl kl)
  · intro i a hi ha
    have H : ∀ i : Fin 10, (triples[i.val]!).all (fun v => decide (v<5)) = true := by decide +kernel
    have av := of_decide_eq_true (List.all_eq_true.mp (H ⟨i,hi⟩) a ha)
    exact L.mem _ _ (tb hi) ((spec.2 ⟨i,hi⟩).2.2 ⟨a,av⟩ ha)
  · intro i j hi hj colors
    apply L.radii _ _ (tb hi) (tb hj)
    let word := perm.map fun j => c[r[j]!]!
    have len : word.length = 10 := by simp [word,perm,permTriples,triples]
    have digits : ∀ x ∈ word, x < 3 := by
      intro x hx
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
      have H : colMaps.all (fun c => c.all fun n => decide (n<3)) = true := by decide +kernel
      let k := r[t]!
      change c[k]! < 3
      by_cases lt : k < c.length
      · rw [getElem!_pos c k lt]
        exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp H _ hc) _ (List.getElem_mem lt))
      · rw [getElem!_neg c k lt]; decide
    have read (a : Nat) (ha : a<10) :
        (List.ofFn fun i => (f i).val)[ti a]! = c[r[a]!]! := by
      let ix : Fin 10 := ⟨ti a,tb ha⟩
      have V := congrArg (fun (w : List Nat) => w[ix.val]!) (unpack_code f)
      rw [← V]
      unfold unpack
      rw [getElem!_pos _ _ (by simpa only [List.length_ofFn] using ix.isLt),List.getElem_ofFn]
      change (finFunctionFinEquiv f).val / 3 ^ (ti a) % 3 = _
      rw [← eq,unpack_digit word digits _ (by rw [len]; exact tb ha)]
      have plen : perm.length = 10 := by simp [perm,permTriples,triples]
      have lt : ti a < perm.length := plen ▸ tb ha
      rw [getElem!_pos word (ti a) (len ▸ tb ha)]
      simp only [word,List.getElem_map]
      have h := (spec.2 ⟨a,ha⟩).2.1
      change perm[ti a]! = a at h
      rw [getElem!_pos perm (ti a) lt] at h
      rw [h]
    rw [read i hi, read j hj,colors]
end Erdos831.Laurent
