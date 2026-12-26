module

public import Gacs.Paper.Uniform.LiveFence
public import Gacs.Paper.Uniform.LiveMask

@[expose] public section

/- #6845. One oriented lane of paced transfer.
   All fields, including the optional tap, come from the same input Card triple. -/
namespace Gacs.Paper.Uniform.Live.Pace23
open Twelve

structure Layout where
  q : ℕ
  last : Bool → ℤ
  contact : Face → Face → Bool → Bool → Edge
  guard : Field → Bool → Face → Letter → Letter

def atLevel (s : Level) : Layout :=
  ⟨s.Q,endAddr s,edge s,fun f l x z => ageSeal s f l x .guarded (fence s .guarded z)⟩

def port (g : Layout) (i : Ten.Input Card) (k land back : Bool) : Option Bool :=
  let d := if back then !k else k
  if (land != back) && (i.center.here.addr == g.last d) then none
  else path (g.contact i.center.here (i.side d).here d (i.adjacent d)) back land

def phase (a : Letter) : Bool := a.any Stamp.flag
def rest (a : Letter) : ℕ := min 2 ((a.map Stamp.target).getD 0)

def ready (g : Layout) (i : Ten.Input Card) (k land : Bool) : Bool :=
  let a := i.center.mail k land .age
  let rear := port g i k land true
  let fore := port g i k land false
  rest a == 0 &&
    rear.all (fun l => phase ((i.side (!k)).mail k l .age) != phase a) &&
    fore.all (fun l => phase ((i.side k).mail k l .age) == phase a)

def marker (x : Face) (old : Letter) (flip : Bool) : Stamp :=
  let n := if flip then 2 else rest old - 1
  ⟨n,n,x.age,if flip then !phase old else phase old,false⟩

def valid (g : Layout) (a : Stamp) := a.origin == a.target && decide (a.target < g.q)

def next (g : Layout) (a : Letter) : ℕ :=
  match a with
  | none => 0
  | some z => if valid g z && decide (z.target+1 < g.q) then z.target+1 else 0

/-- A real target with no .util stamp represents an addressed blank.
    The .newborn slot stores the target even for that blank. -/
structure Move where
  index : Stamp
  active : Bool
  mark : Mutation
  data : Mutation
  pay : Mutation
  deriving Repr, BEq

def blank (j : ℕ) : Move := ⟨⟨j,j,0,false,false⟩,false,.clear,.clear,.clear⟩

def born (x : Face) : Move :=
  ⟨issued x .newborn,true,.post (issued x .doomed),.post (issued x .util),.post (issued x .pay)⟩

def advance (g : Layout) (i : Ten.Input Card) (k land : Bool) : Move :=
  let old := i.center
  let up := i.side (!k)
  let p := port g i k land true
  let addr := p.bind (fun l => up.mail k l .newborn)
  let j : ℕ := match p with
    | none => next g (old.mail k land .newborn)
    | some _ => ((addr.filter (valid g)).map Stamp.target).getD 0
  if !land && old.here.member && old.here.addr == (j:ℤ) then born old.here
  else
    let link := g.contact old.here up.here (!k) (i.adjacent (!k))
    match p, addr with
    | some l, some z =>
      match up.mail k l .util, up.mail k l .pay, up.mail k l .doomed with
      | some a, some b, some c =>
        if valid g z && a.target == j && b.target == j && c.target == j &&
            valid g a && valid g b && valid g c then
          ⟨stamped link z,true,.move (stamped link c) (track k l .doomed),
            .move (stamped link a) (track k l .util),.move (stamped link b) (track k l .pay)⟩
        else blank j
      | _, _, _ => blank j
    | _, _ => blank j

structure Call where
  clock : Stamp
  taken : Option Move
  tap : Option Move
  deriving Repr, BEq

def step (g : Layout) (i : Ten.Input Card) (k land : Bool) : Call :=
  let x := i.center
  let flip := ready g i k land
  let m := marker x.here (x.mail k land .age) flip
  if flip then
    let w := advance g i k land
    let hit := land && x.here.member && x.here.addr == (w.index.target:ℤ)
    ⟨m,some w,if hit then some w else none⟩
  else ⟨m,none,none⟩

def Call.edit (a : Call) (f : Field) : Mutation :=
  match f, a.taken with
  | .age, _ => .post a.clock
  | _, none => .keep
  | .newborn, some w => .post w.index
  | .doomed, some w => w.mark
  | .util, some w => w.data
  | .pay, some w => w.pay

def writeback (g : Layout) (i : Ten.Input Card) (k l : Bool) (a : Call) (f : Field) : Letter :=
  g.guard f l i.center.here ((a.edit f).replace (i.center.mail k l f))

def tapPair (k : Bool) (d : ℕ) (o : Orders) : Mutation → Orders
  | .keep => o
  | .move _ src => o.pair d (some (!k)) src
  | .clear => o.constant d false
  | .post _ => o  -- posting on a sending lane never taps

def Call.write (a : Call) (k land : Bool) (o : Orders) : Orders :=
  let data := (a.edit .util).write k land .util o
  let pay := (a.edit .pay).write k land .pay data
  match a.tap with
  | none => pay
  | some w => tapPair k (Slot.received (!k))
      (tapPair k (Slot.retrieved (!k)) pay w.data) w.pay

def physical (s : Level) (i : Ten.Input Card) (k l : Bool) : Call := step (atLevel s) i k l

def sent (s : Level) (i : Ten.Input Card) : Rack := fun k l =>
  writeback (atLevel s) i k l (physical s i k l)

def issue (s : Level) (i : Ten.Input Card) (o : Orders) : Orders :=
  [false,true].foldl (fun u k =>
    [false,true].foldl (fun v l => (physical s i k l).write k l v) u) o
end Gacs.Paper.Uniform.Live.Pace23
