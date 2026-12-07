module

public import Erdos831.DirectionWords
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace Erdos831.Laurent

def pack (w : List Nat) := w.foldr (fun digit acc => digit+3*acc) 0
def unpack (i : Nat) := List.ofFn (fun j : Fin 10 => i/3^j.val%3)
def perms : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (perms n).flatMap fun p => (List.range (n+1)).map fun i => p.take i ++ n::p.drop i
def colMaps := perms 3
def vertexMaps := (perms 5).map fun p =>
  triples.map fun t => triples.findIdx (fun s => t.all fun i => s.contains p[i]!)
def orbit (w : List Nat) := vertexMaps.flatMap fun v =>
  colMaps.map fun c => pack (v.map fun j => c[w[j]!]!)

def bits : List Nat → Nat
  | [] => 0
  | i::is => (1 <<< i) ||| bits is

theorem bits_mem {is : List Nat} {i : Nat} : (bits is).testBit i = true ↔ i ∈ is := by
  induction is with
  | nil => simp [bits]
  | cons j js ih =>
    simp only [bits,Nat.shiftLeft_eq,one_mul,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def combined : List (List Nat) → Nat
  | [] => 0
  | w::ws => bits (orbit w) ||| combined ws

theorem combined_mem {ws : List (List Nat)} {i : Nat} :
    (combined ws).testBit i = true ↔ ∃ w ∈ ws, i ∈ orbit w := by
  induction ws with
  | nil => simp [combined]
  | cons w ws ih => simp [combined,bits_mem,ih]

def chords : List (List Nat) := edges.map fun (p,q) =>
  (triples.zipIdx.filter fun (t,_) => t.contains p && t.contains q).map Prod.snd
def legal (w : List Nat) := chords.all fun
  | [a,b,c] => !(w[a]! == w[b]! && w[b]! == w[c]!)
  | _ => false

theorem unpack_code (w : Fin 10 → Fin 3) :
    unpack (finFunctionFinEquiv w).val = List.ofFn (fun i => (w i).val) := by
  apply congrArg List.ofFn
  funext i
  exact congrArg (fun f : Fin 10 → Fin 3 => (f i).val) (finFunctionFinEquiv.symm_apply_apply w)
end Erdos831.Laurent
