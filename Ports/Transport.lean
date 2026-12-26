module

public import Ports.BesideNew
public import Lean

/-! CLAUDE_1, 24 December 2026. **Moving a proof to a weaker record.** `transport_seal` copies every definition, inductive
type and theorem which `seal_at` uses and which depends on `Stage.New` or `Stage.flanked`, with these replaced by
`Stage.First` and `Stage.beside`. The kernel checks every copy like any other declaration (`addDecl`); nothing is
assumed. The lemmas which open the guard are not copied: their versions for `First` are proved by hand in
`Ports.BesideNew`. -/

@[expose] public section

open Lean

namespace Gacs.Paper.Frontier.Transport

def home : Name := `Gacs.Paper.Frontier.Beside

def pairs : List (Name × Name) := [
  (`Gacs.Paper.Frontier.Stage.New, `Gacs.Paper.Frontier.Stage.First),
  (`Gacs.Paper.Frontier.Stage.flanked, `Gacs.Paper.Frontier.Stage.beside),
  (`Gacs.Paper.Frontier.Cradle.Glass.GapDates.protection, `Gacs.Paper.Frontier.Cradle.Glass.GapDates.protection_beside),
  (`Gacs.Paper.Frontier.Cradle.Glass.Damage.cluster_of, `Gacs.Paper.Frontier.Cradle.Glass.Damage.cluster_beside),
  (`Gacs.Paper.Frontier.Cradle.Glass.Blank.cluster_of, `Gacs.Paper.Frontier.Cradle.Glass.Blank.cluster_beside),
  (`Gacs.Paper.Frontier.Cradle.Glass.Blank.startup_clear, `Gacs.Paper.Frontier.Cradle.Glass.Blank.startup_beside),
  (`Gacs.Paper.Frontier.Cradle.Glass.Backwatch.prior_watch, `Gacs.Paper.Frontier.Cradle.Glass.Backwatch.prior_beside)]

def rename (n : Name) : Name := Id.run do
  for (a,b) in pairs do
    if a.isPrefixOf n then return n.replacePrefix a b
  if (`Gacs.Paper.Frontier).isPrefixOf n then return n.replacePrefix `Gacs.Paper.Frontier home
  return home ++ n

/-- Library constants never mention the records. -/
def foreign (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i => [`Init,`Lean,`Std,`Mathlib,`Batteries,`Aesop,`Qq,`ProofWidgets,`ImportGraph,`Plausible,`LeanSearchClient].contains
      (env.header.moduleNames[i.toNat]!).getRoot

/-- What a declaration mentions. A constructor or recursor counts as its type, and a type as its constructors. -/
def uses (env : Environment) (c : ConstantInfo) : Array Name :=
  match c with
  | .ctorInfo i => #[i.induct]
  | .recInfo i => i.all.toArray
  | .inductInfo i => (i.ctors.foldl (init := c.type.getUsedConstants) fun l k =>
      match env.find? k with
      | some d => l ++ d.type.getUsedConstants
      | none => l).filter (· != c.name)
  | _ => c.type.getUsedConstants ++ (match c.value? (allowOpaque := true) with
    | some v => v.getUsedConstants
    | none => #[])

partial def dependent (env : Environment) (n : Name) : StateM (Std.HashMap Name Bool) Bool := do
  if n == `Gacs.Paper.Frontier.Stage.New || n == `Gacs.Paper.Frontier.Stage.flanked then return true
  if let some b := (← get)[n]? then return b
  if foreign env n then return false
  modify (·.insert n false)
  let some c := env.find? n | return false
  let mut r := false
  for m in uses env c do
    if ← dependent env m then r := true
  modify (·.insert n r)
  return r

partial def swap (dep : Name → Bool) (e : Expr) : Expr :=
  e.replace fun
    | .const n l => if dep n then some (.const (rename n) l) else none
    | .proj s i b => if dep s then some (.proj (rename s) i (swap dep b)) else none
    | _ => none

partial def copy (dep : Name → Bool) (n : Name) : StateRefT NameSet CoreM Unit := do
  if (← get).contains n || !dep n then return
  modify (·.insert n)
  let n' := rename n
  if (← getEnv).contains n' then return
  let some c := (← getEnv).find? n | throwError "missing {n}"
  match c with
  | .ctorInfo i => copy dep i.induct
  | .recInfo i => for m in i.all do copy dep m
  | .inductInfo i =>
    for m in c.type.getUsedConstants do copy dep m
    let mut ctors : List Constructor := []
    for k in i.ctors do
      let some d := (← getEnv).find? k | throwError "missing {k}"
      for m in d.type.getUsedConstants do
        unless i.all.contains m do copy dep m
      ctors := ctors ++ [{name := rename k, type := swap dep d.type}]
    unless i.all.length == 1 do throwError "mutual {n}"
    addDecl (.inductDecl c.levelParams i.numParams [{name := n', type := swap dep c.type, ctors}] false)
  | .thmInfo i =>
    for m in uses (← getEnv) c do copy dep m
    addDecl (.thmDecl {i with name := n', type := swap dep i.type, value := swap dep i.value, all := [n']})
  | .defnInfo i =>
    for m in uses (← getEnv) c do copy dep m
    addDecl (.defnDecl {i with name := n', type := swap dep i.type, value := swap dep i.value, all := [n']}) (forceExpose := true)
  | _ => throwError "cannot copy {n}"

/-- Copy a theorem with everything it needs. -/
def transport (root : Name) : CoreM Unit := do
  let env ← getEnv
  let (_,s) := (dependent env root).run {}
  let (_,done) ← (copy (fun n => s.getD n false || n == `Gacs.Paper.Frontier.Stage.New || n == `Gacs.Paper.Frontier.Stage.flanked) root).run {}
  logInfo m!"{rename root}: {done.size} declarations"

end Gacs.Paper.Frontier.Transport
