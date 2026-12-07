module

public import Erdos831.Geometry

@[expose] public section

namespace Erdos831.Laurent
abbrev V := Fin 9 → ℤ
abbrev Rel := V × Bool

/-- A signed relation records a Laurent monomial equal to +1 or -1. -/
def signed (b : Bool) : ℂ := if b then -1 else 1
def Holds (m : V → ℂ) (r : Rel) := m r.1 = signed r.2
def sumV (rows : List Rel) (c : List ℤ) : V :=
  ((rows.zip c).map (fun (r,k) => k • r.1)).sum
def parity (rows : List Rel) (c : List ℤ) : Bool :=
  ((rows.zip c).map (fun (r,k) => if r.2 then k else 0)).sum % 2 == 1

theorem signed_pow (b : Bool) (k : ℤ) : signed b ^ k = (-1:ℂ)^(if b then k else 0) := by
  cases b <;> simp [signed]
theorem neg_pow (k : ℤ) : (-1:ℂ)^k = signed (k % 2 == 1) := by
  have : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases this with h | h
  · have e : k = 2*(k/2) := by omega
    rw [h]; simp only [beq_iff_eq,zero_ne_one,signed]
    rw [e,zpow_mul]; norm_num
  · have e : k = 2*(k/2)+1 := by omega
    rw [h]; simp only [beq_self_eq_true,signed,ite_true]
    rw [e,zpow_add₀ (by norm_num),zpow_mul]; norm_num

structure Evaluation (m : V → ℂ) : Prop where
  zero : m 0 = 1
  add : ∀ a b, m (a+b) = m a*m b
  scale : ∀ (i : ℤ) a, m (i • a) = m a ^ i

theorem combination {m : V → ℂ} (h : Evaluation m) (rs : List Rel) (cs : List ℤ)
    (valid : ∀ r ∈ rs, Holds m r) : Holds m (sumV rs cs,parity rs cs) := by
  unfold Holds sumV parity
  rw [← neg_pow]
  have H : ∀ l : List (Rel × ℤ), (∀ e ∈ l, Holds m e.1) →
      m ((l.map fun (r,k) => k • r.1).sum) =
      (-1:ℂ)^((l.map fun (r,k) => if r.2 then k else 0).sum) := by
    intro l
    induction l with
    | nil => simp [h.zero]
    | cons e l ih =>
      intro hh
      have he := hh e (by simp)
      simp only [List.map_cons,List.sum_cons,h.add,h.scale,zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]
      rw [ih (fun e he => hh e (by simp [he]))]
      rcases e with ⟨r,k⟩
      rw [show m r.1 = signed r.2 from he,signed_pow]
  exact H _ (fun e he => valid _ (List.of_mem_zip he).1)

theorem split_square {m : V → ℂ} (h : Evaluation m) (v : V) (e : Holds m (2 • v,false)) :
    Holds m (v,false) ∨ Holds m (v,true) := by
  change m ((2:ℤ) • v) = 1 at e
  rw [h.scale] at e
  change (m v)^2 = 1 at e
  exact sq_eq_one_iff.mp e

/-- A leaf combines signed equations to violate a guard. A split proves a
monomial squares to one and checks both possible signs. -/
inductive Cert where
  | guard (index : Nat) (coeffs : List ℤ)
  | conflict (coeffs : List ℤ)
  | split (v : V) (coeffs : List ℤ) (pos neg : Cert)

def derives (rs : List Rel) (cs : List ℤ) (r : Rel) : Bool :=
  decide (sumV rs cs = r.1) && (parity rs cs == r.2)

def check (gs : List V) (rs : List Rel) : Cert → Bool
  | .guard i cs => i < gs.length && derives rs cs (gs[i]!,false)
  | .conflict cs => derives rs cs (0,true)
  | .split v cs p n => derives rs cs ((2:ℤ) • v,false) &&
      check gs ((v,false)::rs) p && check gs ((v,true)::rs) n

theorem derives_sound {m : V → ℂ} (h : Evaluation m) {rs cs r}
    (ok : derives rs cs r) (valid : ∀ s ∈ rs, Holds m s) : Holds m r := by
  simp only [derives,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  have hc := combination h rs cs valid
  rwa [ok.1,ok.2,Prod.mk.eta] at hc

theorem check_sound {m : V → ℂ} (h : Evaluation m) (gs : List V)
    (avoid : ∀ v ∈ gs, m v ≠ 1) (rs : List Rel) (c : Cert)
    (ok : check gs rs c) (valid : ∀ r ∈ rs, Holds m r) : False := by
  induction c generalizing rs with
  | guard i cs =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    have mem : gs[i]! ∈ gs := by simp [getElem!_pos,ok.1]
    exact avoid _ mem (derives_sound h ok.2 valid)
  | conflict cs =>
    have hn := derives_sound h ok valid
    change m 0 = -1 at hn
    rw [h.zero] at hn
    norm_num at hn
  | split v cs p n ip ineg =>
    simp only [check,Bool.and_eq_true] at ok
    rcases split_square h v (derives_sound h ok.1.1 valid) with hp | hn
    · exact ip _ ok.1.2 (by simpa [hp] using And.intro hp valid)
    · exact ineg _ ok.2 (by simpa [hn] using And.intro hn valid)

end Erdos831.Laurent
