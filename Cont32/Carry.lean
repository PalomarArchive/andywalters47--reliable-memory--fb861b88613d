module

public meta import Cont32.Move
public import Cont32.Trial

/-! `#carry a b c` adds the rebuilt `Carried.a`, `Carried.b`, … with everything they need,
each checked by the kernel. A constant written by hand as `Moved.x` stands in for `x`. -/

public meta section

open Lean Elab Command

namespace Cont32.Move

def ownModule (m : Name) : Bool :=
  let r := m.getRoot
  !(r == `Mathlib || r == `Init || r == `Std || r == `Lean || r == `Batteries || r == `Aesop || r == `Qq || r == `ProofWidgets || r == `Cont32 || r == `Lake || r == `Plausible || r == `ImportGraph || r == `LeanSearchClient)

def seeds : List Name := [`Gacs.Paper.Ten.rows, `Gacs.Paper.Ten.mark, `Gacs.Paper.Ten.marks, `Gacs.Paper.Ten.one, `Gacs.Paper.Ten.bottomSize,
  `Gacs.Paper.Eleven.lower, `Gacs.Paper.Eleven.upper, `Gacs.Paper.SelfOrg.Sample, `Gacs.Paper.SelfOrg.Trial, `Gacs.Paper.Seven.Toss]

def letters : NameSet := [`Gacs.Strong.Word,`Gacs.Strong.Field,`Gacs.Strong.read,`Gacs.Paper.Seven.Rand,`Gacs.Paper.Seven.Det,`Gacs.Paper.Seven.attach].foldl (·.insert ·) {}

def rows : NameSet := [`MeasurableSpace.pi, `Gacs.Paper.Rows, `Gacs.Paper.Seven.Paths, `Gacs.Strong.Path, `MeasureTheory.Measure,
  `Gacs.Paper.Seven.filtration, `Gacs.Strong.Triple, `Gacs.Strong.Table, `Gacs.Paper.Seven.Draw].foldl (·.insert ·) {}

/-- Read these with every width raw. -/
def forced : List Name := [`Gacs.Paper.Lift21.Record]

def name (hand : NameSet) (n : Name) : Name := if hand.contains n then fresh n else `Carried ++ n

def setup : Setup :=
  { table := {}, letters := letters, soft := NameSet.empty.insert `Gacs.Strong.Word, rows := rows, ground := mkFVar ⟨`G⟩,
    raw := `Cont32.Ground.raw, width := `Gacs.Paper.SelfOrg.Bottom.q,
    start := `Gacs.Paper.SelfOrg.Bottom.init, init := `Cont32.Ground.init,
    pinned := [`Gacs.Paper.Frontier.Residual.budget, `Gacs.Paper.Frontier.Cradle.Glass.Wings.tailTime].foldl (·.insert ·) {},
    floor := `Gacs.Paper.Frontier.Stage.s, witness := `Moved.Gacs.Paper.Frontier.Stage.fine }

/-- What a copied proof mentions and only its own module can see is copied too. -/
partial def pull (env full : Environment) (ours : Name → Bool) (n : Name) : StateM Cont32.Move.State Unit := do
  if env.contains n || !ours n || (← get).hit.getD n false then return
  let some c := full.find? n | return
  modify fun s => { s with hit := s.hit.insert n true }
  for k in used c do pull env full ours k
  modify fun s => { s with order := s.order.push n }

partial def scan' (S : Setup) (env full : Environment) (ours : Name → Bool) (hand : NameSet) (n : Name) : StateM Cont32.Move.State Bool := do
  if let some b := (← get).hit[n]? then return b
  let seed := seeds.contains n || hand.contains n
  if !seed && !ours n then
    return false
  let some c := full.find? n | return false
  -- a constructor goes with its family
  if let .ctorInfo v := c then
    discard <| scan' S env full ours hand v.induct
    let b := (← get).hit.getD v.induct false
    modify fun s => { s with hit := s.hit.insert n b }
    return b
  modify fun s => { s with hit := s.hit.insert n false }
  let mut b := seed || forced.contains n
  if !b && (used c).contains S.width then
    b := rawIn S c.type 0 || match c with
      | .thmInfo _ => false
      | _ => match c.value? (allowOpaque := true) with
        | some v => rawIn S v 0
        | none => false
  -- what a hand-written constant used to rest on is not needed any more
  unless hand.contains n do
    let mut us := used c
    if let .inductInfo i := c then
      for m in i.all do
        if let some (.inductInfo i') := full.find? m then
          us := us ++ i'.type.getUsedConstants
          for k in i'.ctors do
            if let some d := full.find? k then us := us ++ d.type.getUsedConstants
    for k in us do
      if ← scan' S env full ours hand k then b := true
  if b then
    match c with
    | .inductInfo i =>
      for m in i.all do modify fun s => { s with hit := s.hit.insert m true }
      for k in i.ctors do modify fun s => { s with hit := s.hit.insert k true }
    | _ => pure ()
  modify fun s => { s with hit := s.hit.insert n b }
  if b then
    unless hand.contains n do for k in used c do pull env full ours k
    modify fun s => { s with order := s.order.push n }
    if isStructure env n && !hand.contains n then
      for f in getStructureFields env n do discard <| scan' S env full ours hand (n ++ f)
  return b

structure World where
  hand : NameSet
  st : State
  env : Environment
  /-- the same imports with all proofs -/
  full : Environment

def world (targets : List Name) : CommandElabM World := do
  let env0 ← getEnv
  -- the module system hides proofs from other modules; read them from the complete compiled files
  let full ← importModules (env0.header.imports.map fun i => {module := i.module}) {}
  let ours (n : Name) : Bool := match full.getModuleIdxFor? n with
    | some i => ownModule full.header.moduleNames[i.toNat]!
    | none => false
  let mut hand : NameSet := {}
  for (n,_) in env0.constants.map₁.toList do
    if n.getRoot == `Moved && !n.isInternalDetail then hand := hand.insert (n.replacePrefix `Moved .anonymous)
  for (n,_) in env0.constants.map₂.toList do
    if n.getRoot == `Moved && !n.isInternalDetail then hand := hand.insert (n.replacePrefix `Moved .anonymous)
  let mut st : State := {}
  for t in targets do st := ((scan' setup env0 full ours hand t).run st).2
  return ⟨hand,st,env0,full⟩

def World.hit (w : World) (n : Name) : Option Name := if w.st.hit.getD n false then some (name w.hand n) else none

def attempts (n : Name) : List (UInt8 × Bool) :=
  if forced.contains n then [(2,false)] else [(0,false),(2,false),(0,true),(2,true)]

def World.decl (w : World) (n : Name) (l : UInt8) (r : Bool) : Option Declaration :=
  build setup (name w.hand) (mkConst `Cont32.Ground) w.hit w.env w.full n l r

elab "#carry " ts:ident+ : command => do
  let w ← world (ts.map (·.getId)).toList
  let mut added : Nat := 0
  for n in w.st.order do
    let nm := name w.hand n
    let env ← getEnv
    if (env.find? nm).isSome then continue
    let some c := w.full.find? n | continue
    match c with
    | .ctorInfo _ | .recInfo _ => continue
    | _ => pure ()
    let mut good := false
    let mut why : Option Exception := none
    for (l,r) in attempts n do
      if !good then
        if let some d := w.decl n l r then
          let back ← getEnv
          let e? : Option Exception ← liftCoreM do
            try
              withOptions (fun o => o.setBool `Elab.async false) (addDecl d (forceExpose := d matches .defnDecl _))
              pure none
            catch e => pure (some e)
          match e? with
          | none =>
            if ((← getEnv).find? nm).isSome then
              good := true
              liftCoreM (enableRealizationsForConst nm)
          | some e =>
            setEnv back
            if why.isNone then why := some e
    unless good do
      match why with
      | some e => throwError m!"{n}: {e.toMessageData}"
      | none => throwError "{n}: cannot rebuild"
    added := added+1
  logInfo m!"carried {added}"

end Cont32.Move
