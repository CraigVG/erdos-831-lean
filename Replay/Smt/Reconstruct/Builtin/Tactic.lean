/-
Copyright (c) 2021-2025 by the authors listed in the file AUTHORS and their
institutional affiliations. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdalrhman Mohamed
-/

/- Modified for offline linear-real certificate replay; see OfflineSmt.NOTICE.md. -/
module

public import Qq
public meta import Qq
public import Smt.Reconstruct.Builtin.Absorb
public meta import Smt.Reconstruct.Builtin.Absorb
public import Lean
public meta import Lean

public meta section

namespace Smt.Reconstruct.Builtin

open Lean Qq

abbrev AbsorbM := StateT (Array Expr) MetaM

def getExprIndex (e : Expr) : AbsorbM Nat := do
  let is ← get
  if let some i := is.findIdx? (· == e) then
    return i
  else
    let size := is.size
    set (is.push e)
    return size

def reify (zero op e : Expr) : AbsorbM Q(Absorb.Expr) := do
  if e == zero then
    return .const ``Absorb.Expr.zero []
  if let .app (.app f l) r := e then if f == op then
    let l ← reify zero op l
    let r ← reify zero op r
    return mkApp2 (.const ``Absorb.Expr.op []) l r
  let i ← getExprIndex e
  return .app (.const ``Absorb.Expr.atom []) (mkNatLit i)

def absorb (mv : MVarId) (zero op : Expr) : MetaM Unit := do
  let some (α, l, _) := (← mv.getType).eq?
    | throwError "[absorb] expected an equality, got {← mv.getType}"
  let u ← Meta.getDecLevel α
  let α : Q(Type $u) ← pure α
  let op : Q($α → $α → $α) ← pure op
  let hα : Q(Absorb $op) ← Meta.synthInstance q(Absorb $op)
  let (l, is) ← (reify zero op l).run #[]
  let ctx : Q(Absorb.Context $α) ← if h : 0 < is.size
    then do let is : Q(RArray $α) ← (RArray.ofArray is h).toExpr q($α) id; pure q(«$is».get)
    else pure q(fun _ => «$hα».zero)
  let h : Q(«$l».containsZero) := .app q(@Eq.refl.{1} Bool) q(true)
  mv.assign q(@Absorb.Expr.eval_eq_zero_from_containsZero $α $op $l $hα $ctx $h)

namespace Tactic

syntax (name := absorb) "absorb" "(" term ", " term ")" : tactic

open Lean.Elab Tactic in
@[tactic absorb] def evalAbsorb : Tactic := fun stx =>
  withMainContext do
    let mv ← Tactic.getMainGoal
    let zero ← elabTerm stx[2] none
    let op ← elabTerm stx[4] none
    Builtin.absorb mv zero op
    replaceMainGoal []

end Tactic

end Smt.Reconstruct.Builtin
