module

public import Smt
public import Smt.Real
public meta import Smt.Reconstruct.Real
public meta import Smt.Tactic.Smt

public meta section
open Lean Elab Tactic Qq
open Smt Smt.Reconstruct
namespace Erdos831.Replay

/-- cvc5's real SUM_UB conclusion is non-strict when every premise is an
equality. Sum the equalities, then provide the non-strict inequality. -/
def realProof : ProofReconstructor := fun pf => do
  let children := pf.getChildren
  if pf.getRule != .ARITH_SUM_UB || children.isEmpty || pf.getResult.getKind! != .LEQ ||
      pf.getResult[0]!.getSort!.isInteger || !children.all (fun p => p.getResult.getKind! == .EQUAL) then
    return ← Smt.Reconstruct.Real.reconstructRealProof pf
  let first := children[0]!
  let mut left : Q(Real) ← reconstructTerm first.getResult[0]!
  let mut right : Q(Real) ← reconstructTerm first.getResult[1]!
  let mut proof : Expr ← Smt.Reconstruct.reconstructProof first
  for p in children[1:] do
    let x : Q(Real) ← reconstructTerm p.getResult[0]!
    let y : Q(Real) ← reconstructTerm p.getResult[1]!
    let h : Q($x = $y) ← Smt.Reconstruct.reconstructProof p
    let s : Q($left = $right) := proof
    proof := q(Smt.Reconstruct.Real.sum_ub₉ $s $h)
    left := q($left + $x)
    right := q($right + $y)
  let h : Q($left = $right) := proof
  addThm q($left ≤ $right) q(le_of_eq $h)

/-- Install the replacement in the main elaboration context of this file. -/
elab "enableEqualitySumReconstruction" : command => do
  let ext := Smt.Attribute.smtExt
  let key := ``Smt.ProofReconstructor
  let before := (ext.getState (← getEnv)).getD key {}
  let entries := (before.erase ``Smt.Reconstruct.Real.reconstructRealProof).insert ``realProof
  modifyEnv fun env => ext.modifyState env fun s => s.insert key entries

end Erdos831.Replay
