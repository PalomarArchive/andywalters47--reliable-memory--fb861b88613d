module

public import Lean

/-! Carry a finished development to a new ground.

Every constant that depends on one of the replaced constants is rebuilt as
`Moved.<old name>`, with one more argument `G : Ground`, and is checked by the kernel
exactly as if it had been written by hand. Constants which do not depend on the
replaced ones are shared. Nothing is trusted: a rebuilt proof which does not check is
reported, and a proof has to be written for it by hand. -/

@[expose] public section

namespace Cont32.Move
open Lean

structure Setup where
  /-- old name ↦ new name; the new constant takes G first -/
  table : NameMap Name
  /-- constants inside whose arguments `b.q+1` is a letter width, not a raw width -/
  letters : NameSet
  /-- those among them which give way to a surrounding row -/
  soft : NameSet
  /-- heads whose arguments speak of physical rows -/
  rows : NameSet
  /-- arity of G on the new constants -/
  ground : Expr
  raw : Name
  width : Name
  start : Name
  init : Name
  /-- facts about a floor which on a ground need that the ground is fine enough for the
  design; a stage has this in its trial, and `witness` reads it off -/
  pinned : NameSet
  floor : Name
  witness : Name

structure State where
  names : NameMap Name := {}
  /-- does the constant depend on a replaced one? -/
  hit : Std.HashMap Name Bool := {}
  order : Array Name := #[]

abbrev M := ReaderT Setup (StateT State CoreM)

def fresh (n : Name) : Name := `Moved ++ n

def used (c : ConstantInfo) : Array Name := Id.run do
  let mut us := c.type.getUsedConstants
  if let some v := c.value? (allowOpaque := true) then us := us ++ v.getUsedConstants
  if let .inductInfo i := c then us := us ++ i.ctors.toArray ++ i.all.toArray
  if let .ctorInfo i := c then us := us.push i.induct
  if let .recInfo i := c then us := us ++ i.all.toArray
  return us

/-- Decide dependence, and list the dependent constants in a good order. -/
partial def scan (env : Environment) (ours : Name → Bool) (n : Name) : M Bool := do
  let S ← read
  if let some b := (← get).hit[n]? then return b
  if S.table.contains n then
    modify fun s => { s with hit := s.hit.insert n true }
    return true
  unless ours n do
    modify fun s => { s with hit := s.hit.insert n false }
    return false
  let some c := env.find? n | return false
  -- cycles only run through one inductive family
  modify fun s => { s with hit := s.hit.insert n false }
  let mut b := false
  for k in used c do
    if ← scan env ours k then b := true
  if b then
    if let .inductInfo i := c then
      for k in i.ctors do modify fun s => { s with hit := s.hit.insert k true }
  modify fun s => { s with hit := s.hit.insert n b }
  if b then modify fun s => { s with order := s.order.push n }
  return b

def isWidth (S : Setup) (e : Expr) : Option Expr :=
  match e with
  | .app (.app (.app (.app (.app (.app (.const ``HAdd.hAdd _) _) _) _) _) a) o =>
    if a.isAppOfArity S.width 1 && o.nat? == some 1 then some a else none
  | .app (.const ``Nat.succ _) a => if a.isAppOfArity S.width 1 then some a else none
  | _ => none

/-- 0: a bare `b.q+1` is a raw width. 1: below a head that takes letters. 2: below a head
that takes physical rows, where every width is raw. -/
structure Key where
  ptr : USize
  mode : UInt8
  wrap : Bool
deriving BEq, Hashable

unsafe def moveCore (S : Setup) (hit : Name → Option Name) (w : Bool) (e : Expr) (l : UInt8) :
    StateM (Std.HashMap Key Expr) Expr := do
  let k : Key := ⟨ptrAddrUnsafe e,l,w⟩
  if let some r := (← get)[k]? then return r
  let r ← match e with
    | .const n us => pure <| match hit n with
      | some m => mkApp (.const m us) S.ground
      | none => e
    | .app .. => do
      match if l == 1 then none else isWidth S e with
      | some a => return mkApp2 (.const S.raw []) S.ground (← moveCore S hit w a l)
      | none =>
        let f := e.getAppFn
        let l' := match f with
          | .const n _ => if S.rows.contains n then 2 else if S.letters.contains n && !(l == 2 && S.soft.contains n) then 1 else l
          | _ => l
        let mut r ← moveCore S hit w f l
        let pin := match f with
          | .const n _ => S.pinned.contains n
          | _ => false
        for a in e.getAppArgs do
          r := .app r (← moveCore S hit w a l')
          if pin && a.isAppOfArity S.floor 3 then
            let mut z := mkApp (.const S.witness []) S.ground
            for b in a.getAppArgs do z := .app z (← moveCore S hit w b l')
            r := .app r z
        -- the start letter of the automaton is written as a raw letter
        if w && l != 1 && f.isConstOf S.start && e.getAppNumArgs == 2 then
          r := mkApp3 (.const S.init []) S.ground (.app (.const S.width []) e.getAppArgs[0]!) r
        pure r
    | .lam n t b i => return .lam n (← moveCore S hit w t l) (← moveCore S hit w b l) i
    | .forallE n t b i =>
      -- a map from sites to letters is a physical row
      let l' := if t.isConstOf ``Int && !b.isForall then 2 else l
      return .forallE n (← moveCore S hit w t l) (← moveCore S hit w b l') i
    | .letE n t v b d => return .letE n (← moveCore S hit w t l) (← moveCore S hit w v l) (← moveCore S hit w b l) d
    | .mdata d b => return .mdata d (← moveCore S hit w b l)
    | .proj n i b =>
      let b' ← moveCore S hit w b l
      pure <| .proj ((hit n).getD n) i b'
    | _ => pure e
  modify fun c => c.insert k r
  return r

@[implemented_by moveCore]
opaque moveSafe (S : Setup) (hit : Name → Option Name) (w : Bool) (e : Expr) (l : UInt8) : StateM (Std.HashMap Key Expr) Expr

def move (S : Setup) (hit : Name → Option Name) (e : Expr) (l : UInt8 := 0) (w : Bool := false) : Expr := ((moveSafe S hit w e l).run {}).1

/-- Does the expression speak of the raw width? -/
def rawIn (S : Setup) (e : Expr) (l : UInt8) : Bool :=
  (move S (fun _ => none) e l).getUsedConstants.contains S.raw

inductive Result
  | ok | badType (m : String) | badProof (m : String) | blocked (n : Name)

/-- Add one rebuilt declaration. -/
def build (S : Setup) (fresh : Name → Name) (gty : Expr) (hit : Name → Option Name) (env full : Environment) (n : Name) (l : UInt8 := 0) (w : Bool := false) :
    Option Declaration := do
  let c ← full.find? n
  let bindT (t : Expr) (bi : BinderInfo := .default) := Expr.forallE `G gty ((move S hit t l w).abstract #[S.ground]) bi
  let bindV (t : Expr) := Expr.lam `G gty ((move S hit t l w).abstract #[S.ground]) .default
  let nm := fresh n
  match c with
  | .thmInfo v => some <| .thmDecl { name := nm, levelParams := v.levelParams, type := bindT v.type, value := bindV v.value, all := [nm] }
  | .defnInfo v => some <| .defnDecl { name := nm, levelParams := v.levelParams, type := bindT v.type (if env.isProjectionFn n then .implicit else .default), value := bindV v.value, hints := v.hints, safety := v.safety, all := [nm] }
  | .opaqueInfo v => some <| .opaqueDecl { name := nm, levelParams := v.levelParams, type := bindT v.type, value := bindV v.value, isUnsafe := v.isUnsafe, all := [nm] }
  | .inductInfo v =>
    let types ← v.all.mapM fun m => do
      let .inductInfo i ← full.find? m | none
      let ctors ← i.ctors.mapM fun k => do
        let .ctorInfo c ← full.find? k | none
        some { name := fresh k, type := bindT c.type .implicit : Constructor }
      some { name := fresh m, type := bindT i.type, ctors := ctors : InductiveType }
    some <| .inductDecl v.levelParams (v.numParams+1) types v.isUnsafe
  | _ => none

end Cont32.Move
