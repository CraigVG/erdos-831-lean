/- Reconstruct a stored finite proof DAG using the pure Lean replay rules.
An output is accepted only by Lean's kernel as a proof of the actual goal. -/
module
public import Smt.Reconstruct.Builtin
public meta import Smt.Reconstruct.Builtin
public import Smt.Reconstruct.Prop
public meta import Smt.Reconstruct.Prop
public import Smt.Reconstruct.UF
public meta import Smt.Reconstruct.UF
public import Smt.Reconstruct.Real
public meta import Smt.Reconstruct.Real
public import FrozenCvc5
public meta import FrozenCvc5

public meta section
open Lean Meta Elab Tactic

namespace Erdos831.Offline

/-- Solver Boolean equality is represented by equality of propositions. The
original geometry constraints use iff. Only proof-producing simplification is
used to transport each input proof to the precise reconstructed proposition. -/
def matchAssumption (ctx : Simp.Context) (h type : Expr) : MetaM Expr := do
  let t ← inferType h
  if ← isDefEq t type then return h
  let (a, _) ← simp t ctx
  let (b, _) ← simp type ctx
  unless ← isDefEq a.expr b.expr do
    throwError "certificate assumption mismatch\nactual: {t}\nexpected: {type}\nnormalized actual: {a.expr}\nnormalized expected: {b.expr}"
  let hp ← mkEqMP (← a.getProof) h
  mkEqMPR (← b.getProof) hp

partial def withAssumptions (types : Array Expr) (i : Nat) (fs : Array Expr)
    (k : Array Expr → MetaM Expr) : MetaM Expr := do
  if i == types.size then k fs
  else withLocalDeclD (Name.num `certificateAssumption i) types[i]! fun f =>
    withAssumptions types (i + 1) (fs.push f) k

/-- Decode the hexadecimal proof data embedded in the source. No file or
network access is performed by the tactic. -/
def hexDigit (v : UInt8) : Except String Nat :=
  if v ≥ 48 && v ≤ 57 then .ok (v.toNat - 48)
  else if v ≥ 97 && v ≤ 102 then .ok (v.toNat - 87)
  else .error "non-hexadecimal certificate digit"

def decodeHex (chunks : Array String) : Except String ByteArray := do
  let mut out := ByteArray.empty
  for chunk in chunks do
    let bs := chunk.toUTF8
    unless bs.size % 2 == 0 do throw "odd-length certificate chunk"
    for i in [:bs.size / 2] do
      let hi ← hexDigit bs[2*i]!
      let lo ← hexDigit bs[2*i+1]!
      out := out.push (UInt8.ofNat (hi*16+lo))
  return out

syntax (name := replayCertificate) "replay_certificate" "[" str,* "]" : tactic

elab_rules : tactic
  | `(tactic| replay_certificate [$chunks,*]) => withMainContext do
    let goal ← getMainGoal
    let bytes ← match decodeHex (chunks.getElems.map (·.getString)) with
      | .ok b => pure b
      | .error e => throwError "certificate encoding: {e}"
    let cert ← match cvc5.Certificate.decode bytes with
      | .ok c => pure c
      | .error e => throwError "certificate: {e}"
    let mut names : Std.HashMap String Expr := {}
    let mut hs := #[]
    for f in (← getLCtx).getFVarIds do
      let decl ← f.getDecl
      let n := decl.userName.eraseMacroScopes.toString
      if n.startsWith "v_" then names := names.insert (n.drop 2).toString decl.toExpr
      else if n.startsWith "cert_h" then hs := hs.push decl.toExpr
    unless hs.size == cert.assumptions.size do
      throwError "certificate input count: {cert.assumptions.size}; theorem hypothesis count: {hs.size}"
    let ctx : Smt.Reconstruct.Context := { userNames := names }
    let (types, state) ← (cert.assumptions.mapM fun i => Smt.Reconstruct.reconstructTerm ⟨cert, i⟩).run ctx |>.run {}
    let mut thms : SimpTheorems := {}
    for lem in #[``eq_iff_iff, ``and_true, ``true_and, ``and_assoc, ``or_assoc, ``false_or, ``or_false, ``not_not] do
      thms ← thms.addConst lem
    let simpCtx ← Simp.mkContext (simpTheorems := #[thms])
    let values ← (hs.zip types).mapM fun (h, t) => matchAssumption simpCtx h t
    let root := cert.root
    let lambda ← withAssumptions types 0 #[] fun fs => do
      let (p, _) ← (Smt.Reconstruct.withAssums fs (Smt.Reconstruct.reconstructProof root)).run ctx |>.run state
      let p ← instantiateMVars p
      unless !(p.hasMVar) do throwError "reconstruction left a metavariable"
      unless ← isDefEq (← inferType p) (mkConst ``False) do
        throwError "certificate does not conclude False"
      mkLambdaFVars fs p
    goal.assign (mkAppN lambda values)
    replaceMainGoal []

end Erdos831.Offline
