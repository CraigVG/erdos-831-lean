module

public import Erdos831.LocalReduction
public import Mathlib.Data.Fin.Embedding

@[expose] public section
namespace Erdos831.RankedPlane
open Join
set_option maxRecDepth 8192

abbrev Ranks6 := Fin 6 → Fin 6 → Fin 6 → Fin 4
def deletionWord (r : Ranks6) (d : Fin 6) : List Nat := List.ofFn fun i : Fin 10 =>
  let t := faces i; (r (d.succAbove t.1) (d.succAbove t.2.1) (d.succAbove t.2.2)).val

def low (r : Ranks6) : List Nat := [(r 0 1 5).val,(r 0 2 5).val,(r 1 2 5).val,
  (r 0 3 5).val,(r 1 3 5).val,(r 2 3 5).val]
def high (r : Ranks6) : List Nat := [(r 0 4 5).val,(r 1 4 5).val,(r 2 4 5).val,(r 3 4 5).val]

theorem packed_bound (w : List Nat) (b : ∀i∈w,i<4) : pack4 w < 4^w.length := by
  induction w with
  | nil => decide
  | cons a l ih =>
    have ha := b a (by simp)
    have hl := ih (fun i hi => b i (by simp [hi]))
    change a+4*pack4 l < 4^(l.length+1)
    rw [pow_succ]; omega

private theorem low_b (r : Ranks6) : ∀i∈low r,i<4 := by
  intro i hi
  simp only [low,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> exact Fin.isLt _
private theorem high_b (r : Ranks6) : ∀i∈high r,i<4 := by
  intro i hi
  simp only [high,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> exact Fin.isLt _

theorem projection_digits (r : Ranks6) (d : Fin 5) :
    project (deletionWord r d.castSucc) =
      ((quadKeys (deletionWord r 5))[d.val]!,extension (pack4 (low r)) (pack4 (high r)) d.val) := by
  have L (i : Nat) (hi : i<6) : Join.digit (pack4 (low r)) i = (low r)[i]! :=
    pack_digit _ (low_b r) i hi
  have H (i : Nat) (hi : i<4) : Join.digit (pack4 (high r)) i = (high r)[i]! :=
    pack_digit _ (high_b r) i hi
  fin_cases d
  · apply Prod.ext
    · rfl
    · change ((r 1 2 5).val + 4*((r 1 3 5).val + 4*((r 2 3 5).val + 4*((r 1 4 5).val + 4*((r 2 4 5).val + 4*((r 3 4 5).val + 4*0)))))) = (Join.digit (pack4 (low r)) 2 + 4*(Join.digit (pack4 (low r)) 4 + 4*(Join.digit (pack4 (low r)) 5 + 4*0))) + 64*(Join.digit (pack4 (high r)) 1 + 4*(Join.digit (pack4 (high r)) 2 + 4*(Join.digit (pack4 (high r)) 3 + 4*0)))
      rw [L 2 (by decide), L 4 (by decide), L 5 (by decide), H 1 (by decide), H 2 (by decide), H 3 (by decide)]
      change ((r 1 2 5).val + 4*((r 1 3 5).val + 4*((r 2 3 5).val + 4*((r 1 4 5).val + 4*((r 2 4 5).val + 4*((r 3 4 5).val + 4*0)))))) = ((r 1 2 5).val + 4*((r 1 3 5).val + 4*((r 2 3 5).val + 4*0))) + 64*((r 1 4 5).val + 4*((r 2 4 5).val + 4*((r 3 4 5).val + 4*0)))
      ring
  · apply Prod.ext
    · rfl
    · change ((r 0 2 5).val + 4*((r 0 3 5).val + 4*((r 2 3 5).val + 4*((r 0 4 5).val + 4*((r 2 4 5).val + 4*((r 3 4 5).val + 4*0)))))) = (Join.digit (pack4 (low r)) 1 + 4*(Join.digit (pack4 (low r)) 3 + 4*(Join.digit (pack4 (low r)) 5 + 4*0))) + 64*(Join.digit (pack4 (high r)) 0 + 4*(Join.digit (pack4 (high r)) 2 + 4*(Join.digit (pack4 (high r)) 3 + 4*0)))
      rw [L 1 (by decide), L 3 (by decide), L 5 (by decide), H 0 (by decide), H 2 (by decide), H 3 (by decide)]
      change ((r 0 2 5).val + 4*((r 0 3 5).val + 4*((r 2 3 5).val + 4*((r 0 4 5).val + 4*((r 2 4 5).val + 4*((r 3 4 5).val + 4*0)))))) = ((r 0 2 5).val + 4*((r 0 3 5).val + 4*((r 2 3 5).val + 4*0))) + 64*((r 0 4 5).val + 4*((r 2 4 5).val + 4*((r 3 4 5).val + 4*0)))
      ring
  · apply Prod.ext
    · rfl
    · change ((r 0 1 5).val + 4*((r 0 3 5).val + 4*((r 1 3 5).val + 4*((r 0 4 5).val + 4*((r 1 4 5).val + 4*((r 3 4 5).val + 4*0)))))) = (Join.digit (pack4 (low r)) 0 + 4*(Join.digit (pack4 (low r)) 3 + 4*(Join.digit (pack4 (low r)) 4 + 4*0))) + 64*(Join.digit (pack4 (high r)) 0 + 4*(Join.digit (pack4 (high r)) 1 + 4*(Join.digit (pack4 (high r)) 3 + 4*0)))
      rw [L 0 (by decide), L 3 (by decide), L 4 (by decide), H 0 (by decide), H 1 (by decide), H 3 (by decide)]
      change ((r 0 1 5).val + 4*((r 0 3 5).val + 4*((r 1 3 5).val + 4*((r 0 4 5).val + 4*((r 1 4 5).val + 4*((r 3 4 5).val + 4*0)))))) = ((r 0 1 5).val + 4*((r 0 3 5).val + 4*((r 1 3 5).val + 4*0))) + 64*((r 0 4 5).val + 4*((r 1 4 5).val + 4*((r 3 4 5).val + 4*0)))
      ring
  · apply Prod.ext
    · rfl
    · change ((r 0 1 5).val + 4*((r 0 2 5).val + 4*((r 1 2 5).val + 4*((r 0 4 5).val + 4*((r 1 4 5).val + 4*((r 2 4 5).val + 4*0)))))) = (Join.digit (pack4 (low r)) 0 + 4*(Join.digit (pack4 (low r)) 1 + 4*(Join.digit (pack4 (low r)) 2 + 4*0))) + 64*(Join.digit (pack4 (high r)) 0 + 4*(Join.digit (pack4 (high r)) 1 + 4*(Join.digit (pack4 (high r)) 2 + 4*0)))
      rw [L 0 (by decide), L 1 (by decide), L 2 (by decide), H 0 (by decide), H 1 (by decide), H 2 (by decide)]
      change ((r 0 1 5).val + 4*((r 0 2 5).val + 4*((r 1 2 5).val + 4*((r 0 4 5).val + 4*((r 1 4 5).val + 4*((r 2 4 5).val + 4*0)))))) = ((r 0 1 5).val + 4*((r 0 2 5).val + 4*((r 1 2 5).val + 4*0))) + 64*((r 0 4 5).val + 4*((r 1 4 5).val + 4*((r 2 4 5).val + 4*0)))
      ring
  · rfl

theorem impossible_join (r : Ranks6) (first : deletionWord r 5 ∈ inputs)
    (other : ∀ d : Fin 5, project (deletionWord r d.castSucc) ∈ projections inputs) : False := by
  have L := packed_bound (low r) (low_b r)
  have H := packed_bound (high r) (high_b r)
  rw [show (low r).length = 6 by rfl, show (4:Nat)^6=4096 by decide] at L
  rw [show (high r).length = 4 by rfl, show (4:Nat)^4=256 by decide] at H
  refine six_join first L H ?_
  intro d
  rw [←projection_digits r d]
  exact other d

#print axioms impossible_join
end Erdos831.RankedPlane
