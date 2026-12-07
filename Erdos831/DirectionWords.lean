module

public import Erdos831.Laurent

@[expose] public section

namespace Erdos831.Laurent

/-- Lexicographic labels used in the preprint. Edge 01 has normalized slope 1. -/
def edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def triples : List (List Nat) := [[0,1,2],[0,1,3],[0,1,4],[0,2,3],[0,2,4],
  [0,3,4],[1,2,3],[1,2,4],[1,3,4],[2,3,4]]
def quads : List (List Nat) := [[0,1,2,3],[0,1,2,4],[0,1,3,4],[0,2,3,4],[1,2,3,4]]
def edge (i j : Nat) : V := fun n => if edges.idxOf (min i j,max i j) = n.val+1 then 1 else 0

def guardRows : List V := (triples.flatMap fun
  | [i,j,k] => [edge i j-edge i k,edge j i-edge j k,edge k i-edge k j]
  | _ => []) ++ (quads.filterMap fun
  | [i,j,k,l] => some (edge i k+edge j l-edge i l-edge j k)
  | _ => none)

structure ChordPair where
  i : Nat
  j : Nat
  p : Nat
  q : Nat
  r : Nat
  s : Nat

def chordPairs : List ChordPair := triples.zipIdx.flatMap fun (t,i) =>
  triples.zipIdx.filterMap fun (u,j) => do
    guard (i < j)
    let [p,q] := t.filter (· ∈ u) | none
    let [r] := t.filter (· ∉ u) | none
    let [s] := u.filter (· ∉ t) | none
    return ⟨i,j,p,q,r,s⟩

def wordRows (w : List Nat) : List Rel := (chordPairs.filter fun c => w[c.i]! == w[c.j]!).map
  fun c => (edge c.p c.r + edge c.p c.s - edge c.q c.r - edge c.q c.s,false)

end Erdos831.Laurent
