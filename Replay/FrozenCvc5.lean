/-
Read-only data representation of the cvc5 1.3.2 proof DAG. No solver, FFI,
external command, axiom, or proof-producing primitive is provided here. The
reconstruction in Smt.Reconstruct constructs ordinary Lean proof expressions.
See OfflineSmt.NOTICE.md for upstream provenance and the certificate format.
-/
module
public import Lean
public import FrozenCvc5.Enums

public section
namespace cvc5

structure TermNode where
  kind : Kind
  sort : SortKind
  children : Array Nat := #[]
  symbol : String := ""
  rational : Rat := 0
  integer : Int := 0
  boolean : Bool := false
  skolem : SkolemId := .NONE
  indices : Array Nat := #[]
  deriving Inhabited

structure ProofNode where
  rule : ProofRule
  rewrite : ProofRewriteRule := .NONE
  result : Nat
  arguments : Array Nat
  children : Array Nat
  deriving Inhabited

structure Certificate where
  terms : Array TermNode
  proofs : Array ProofNode
  /-- Terms for the supplied root hypotheses, in the theorem's binder order. -/
  assumptions : Array Nat
  deriving Inhabited

structure «Sort» where
  kind : SortKind
  deriving Inhabited, BEq
instance : Hashable cvc5.Sort := ⟨fun s => hash s.kind.ctorIdx⟩
instance : ToString cvc5.Sort := ⟨fun s => toString s.kind⟩
def Sort.getKind! (s : cvc5.Sort) : SortKind := s.kind
def Sort.isInteger (s : cvc5.Sort) : Bool := s.kind == .INTEGER_SORT

structure Term where
  cert : Certificate
  id : Nat
  deriving Inhabited
-- Terms and proofs are only compared within one certificate/reconstruction context.
instance : BEq Term := ⟨fun a b => a.id == b.id⟩
instance : Hashable Term := ⟨fun t => hash t.id⟩
def Term.node (t : Term) : TermNode := t.cert.terms[t.id]!
instance : ToString Term := ⟨fun t => s!"term#{t.id} ({t.node.kind})"⟩
def Term.getKind! (t : Term) : Kind := t.node.kind
def Term.getSort! (t : Term) : cvc5.Sort := ⟨t.node.sort⟩
def Term.getSymbol! (t : Term) : String := t.node.symbol
def Term.hasSymbol! (t : Term) : Bool := !t.node.symbol.isEmpty
def Term.getId! (t : Term) : Nat := t.id
def Term.getNumChildren (t : Term) : Nat := t.node.children.size
def Term.getChildren (t : Term) : Array Term := t.node.children.map (Term.mk t.cert)
instance [Monad m] : ForIn m Term Term where
  forIn t b f := forIn t.getChildren b f
instance : GetElem Term Nat Term (fun t i => i < t.getNumChildren) where
  getElem t i _ := ⟨t.cert, t.node.children[i]!⟩
def Term.getRationalValue! (t : Term) : Rat := t.node.rational
def Term.getIntegerValue! (t : Term) : Int := t.node.integer
def Term.getBooleanValue! (t : Term) : Bool := t.node.boolean
def Term.getSkolemId! (t : Term) : SkolemId := t.node.skolem
def Term.getSkolemIndices! (t : Term) : Array Term := t.node.indices.map (Term.mk t.cert)

structure Proof where
  cert : Certificate
  id : Nat
  deriving Inhabited
instance : BEq Proof := ⟨fun a b => a.id == b.id⟩
instance : Hashable Proof := ⟨fun p => hash p.id⟩
def Proof.node (p : Proof) : ProofNode := p.cert.proofs[p.id]!
instance : ToString Proof := ⟨fun p => s!"proof#{p.id} ({p.node.rule})"⟩
def Proof.getRule (p : Proof) : ProofRule := p.node.rule
def Proof.getRewriteRule! (p : Proof) : ProofRewriteRule := p.node.rewrite
def Proof.getResult (p : Proof) : Term := ⟨p.cert, p.node.result⟩
def Proof.getArguments (p : Proof) : Array Term := p.node.arguments.map (Term.mk p.cert)
def Proof.getChildren (p : Proof) : Array Proof := p.node.children.map (Proof.mk p.cert)

namespace Certificate
structure Cursor where
  data : ByteArray
  pos : Nat := 0
abbrev DecodeM := StateT Cursor (Except String)

def byte : DecodeM Nat := do
  let s ← get
  let some b := s.data[s.pos]? | throw "truncated certificate"
  set { s with pos := s.pos + 1 }
  return b.toNat

/-- Unsigned base-128 variable-length integer (at most 64 bits). -/
def varNat : DecodeM Nat := do
  let mut n := 0
  let mut pow := 1
  for _ in [:10] do
    let b ← byte
    n := n + (b % 128) * pow
    if b < 128 then return n
    pow := pow * 128
  throw "oversized certificate integer"

def signed : DecodeM Int := do
  let n ← varNat
  if n % 2 == 0 then return Int.ofNat (n / 2)
  return -(Int.ofNat (n / 2 + 1))

def readString : DecodeM String := do
  let size ← varNat
  let s ← get
  if s.pos + size > s.data.size then throw "truncated string"
  let some v := String.fromUTF8? (s.data.extract s.pos (s.pos + size))
    | throw "invalid UTF-8"
  set { s with pos := s.pos + size }
  return v

def codes (parse : Nat → Option α) : DecodeM α := do
  let n ← varNat
  let some x := parse n | throw s!"unknown certificate code {n}"
  return x

def indices (bound : Nat) (backward := false) : DecodeM (Array Nat) := do
  let n ← varNat
  if n > 1000000 then throw "oversized reference list"
  let mut result := #[]
  for _ in [:n] do
    let j ← varNat
    if backward then
      unless j > 0 && j ≤ bound do throw "bad backward reference"
      result := result.push (bound - j)
    else
      unless j < bound do throw "bad reference"
      result := result.push j
  return result

def readTerm (i : Nat) : DecodeM TermNode := do
  let kind ← codes Kind.ofCode?
  let sort ← codes SortKind.ofCode?
  let children ← indices i true
  let mut t : TermNode := { kind, sort, children }
  match kind with
  | .CONSTANT | .VARIABLE => t := { t with symbol := ← readString }
  | .CONST_BOOLEAN =>
    let b ← byte
    unless b ≤ 1 do throw "bad Boolean"
    t := { t with boolean := b == 1 }
  | .CONST_INTEGER =>
    let v ← signed
    t := { t with integer := v, rational := mkRat v 1 }
  | .CONST_RATIONAL =>
    let num ← signed
    let den ← varNat
    unless den > 0 do throw "zero denominator"
    t := { t with rational := mkRat num den, integer := num / den }
  | .SKOLEM => t := { t with skolem := ← codes SkolemId.ofCode?, indices := ← indices i true }
  | _ => pure ()
  return t

def readProof (nt i : Nat) : DecodeM ProofNode := do
  let rule ← codes ProofRule.ofCode?
  let result ← varNat
  unless result < nt do throw "bad proof result reference"
  let arguments ← indices nt
  let children ← indices i true
  let rewrite ← if rule == .DSL_REWRITE || rule == .THEORY_REWRITE then codes ProofRewriteRule.ofCode? else pure .NONE
  return { rule, result, arguments, children, rewrite }

def decodeCore : DecodeM Certificate := do
  unless (← varNat) == 83101 do throw "bad certificate format/version"
  let nt ← varNat
  let np ← varNat
  unless nt > 0 && nt ≤ 1000000 && np > 0 && np ≤ 1000000 do throw "bad certificate counts"
  let mut terms := #[]
  for i in [:nt] do terms := terms.push (← readTerm i)
  let mut proofs := #[]
  for i in [:np] do proofs := proofs.push (← readProof nt i)
  let assumptions ← indices nt
  let s ← get
  unless s.pos == s.data.size do throw "extra trailing certificate bytes"
  return { terms, proofs, assumptions }

def decode (data : ByteArray) : Except String Certificate := do
  let (c, _) ← decodeCore.run { data }
  return c

def root (c : Certificate) : Proof := ⟨c, c.proofs.size - 1⟩
end Certificate
end cvc5
