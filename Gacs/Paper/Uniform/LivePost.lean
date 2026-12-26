module

public import Gacs.Paper.Uniform.LiveRoute

/-! I → G → F. Algorithms 18.1–4, 19.3 and 19.4 for the
equal-width cross-colony fields. No direct access to neighbors'
data: later calls use the same old lane as the scalar stamp. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve

inductive Mutation where
  | keep
  | clear
  | post (a : Stamp)
  | move (a : Stamp) (source : ℕ)
  deriving BEq, Repr, Inhabited

def Mutation.replace (old : Letter) : Mutation → Letter
  | .keep => old
  | .clear => none
  | .post a | .move a _ => some a

def Mutation.write (k land : Bool) (f : Field) (o : Orders) (m : Mutation) : Orders :=
  let dst := track k land f
  match m with
  | .keep => o
  | .clear => o.constant dst false
  | .post _ => o.pair dst none (if f == .pay then Slot.display k else Slot.util)
  | .move _ src => o.pair dst (some (!k)) src

variable (s : Level) (mode : Reading) (i : Ten.Input Card) (k land : Bool) (f : Field)

/-- In the unrolled route the recipient lies in the
*next* colony. A sender's address is never a delivery.
The two tests use the same travel direction. Raw mode retains
the two sign tests of 18.1, even on the sending lane. -/
def before (md : Reading) (x : Face) (k land : Bool) (a : Letter) (side : Bool) : Bool :=
  match a with
  | none => true
  | some p =>
    if md == Reading.literal then decide ((x.addr-p.target) * dir side ≤ 0)
    else !land || decide ((x.addr-p.target) * dir k ≤ 0)

/-- A completed landing acts as a receipt for its sender. It is no
longer a forwarding constraint on the first packet of another wave. This
exception is limited to the addressed receiving register. An extended
crossing carries Adj=false, which records geometry, not completion. -/
def atReceipt (x : Face) (p : Letter) :=
  p.any (fun z => decide (x.addr = (z.target:ℤ)))

def nextReceipt :=
  (mode == .guarded) && (land || (match edge s i.center.here (i.side k).here k (i.adjacent k) with
    | .touching | .extended => true
    | _ => false)) &&
    atReceipt (i.side k).here (forward s i k land f)

def oldReceipt :=
  (mode == .guarded) && land && atReceipt i.center.here (i.center.mail k land f)

/-- Consecutive sweeps can meet inside an extension before a member
receives the tail. Compare both ends cyclically only across this seam. -/
def relayPair (s : Level) (md : Reading) (x : Face) (k : Bool) (a b : Letter) :=
  let atHome (d : Bool) (v : Letter) :=
    v.any fun z => !z.adj && z.origin == (endAddr s d).toNat &&
      z.target == (endAddr s d).toNat
  md == .guarded && !x.member && atHome k a && atHome (!k) b

def move : Mutation :=
  let p := i.center.mail k land f
  let x := i.center.here
  let r := incoming s i k land f
  let free := before mode x k land r.letter k && match p with
    | none => true
    | some a => ack s i k land f a || ((mode == .literal || land) && decide (x.addr = a.target))
  if !(before mode x k land p k && ((ordered k p (forward s i k land f) || nextReceipt s mode i k land f) ||
      relayPair s mode x k p (forward s i k land f))) then .clear
  else if free && before mode x k land p (!k) && ((ordered (!k) p r.letter || oldReceipt mode i k land f) ||
      relayPair s mode x (!k) p r.letter) then
    match r.letter with
    | some a => .move a r.bank
    | none => .clear
  else .keep

/-- p.175. The leading sender may launch a replacement wave only when
its rear is clear and the first receiver is blank or at its own destination.
If either check fails the existing Move-mail clause stays in control. -/
def turnFree :=
  mode == .literal ||
    ((incoming s i k false f).letter.isNone &&
      ((forward s i k false f).isNone || nextReceipt s mode i k false f))

/-- §18.4. A blank behind an acknowledged nonfinal sender need not be the
end of the sweep. Keep that stamp at the leading sender across such holes.
An old stamp outside the two-Q age band cannot make this reservation. -/
def reserveHead (z : Stamp) :=
  let x := i.center.here
  mode == .guarded && x.addr == endAddr s k &&
    (z.target:ℤ) != endAddr s (!k) &&
    (incoming s i k false f).letter.isNone && ack s i k false f z &&
    decide (x.age ≤ z.posted+2*s.Q) && decide (z.posted ≤ x.age+2*s.Q)

/-- S=1 in the five channels of 19.3. A stamp at the
back edge clears only on acknowledgment. Where the post
rule has no assignment, Move-mail remains active. -/
def post : Option Mutation :=
  let x := i.center.here
  if !x.member || decide (s.growing ≤ x.age) || (mode == .literal && f == .pay) then none
  else match i.center.mail k false f with
  | none =>
    if (x.addr == endAddr s k && turnFree s mode i k f) ||
        (forward s i k false f).any (fun q => (q.target:ℤ) == x.addr + dir k)
      then some (.post (issued x f)) else none
  | some z =>
    if x.addr == (z.origin:ℤ) && x.addr == endAddr s (!k) && ack s i k false f z then
      some .clear
    else if reserveHead s mode i k f z then some .keep else none

def edit : Mutation :=
  if !land then (post s mode i k f).getD (move s mode i k false f)
  else move s mode i k true f

def sent : Rack :=
  fun d l g => (edit s mode i d l g).replace (i.center.mail d l g)

def send (o : Orders) : Orders :=
  [false,true].foldl (fun b d =>
    [false,true].foldl (fun a l =>
      [Field.util,.pay].foldl (fun c g => (edit s mode i d l g).write d l g c) a) b) o

/-- For the equal-width algorithm the origin and destination
are the same raw column. k denotes motion, !k the source
side. Literal receive indexes the neighbor's own d=-1 lane,
as displayed in 18.2. At a crossing this is not the peer. -/
def addressed : Option (Stamp × Ref) := do
  let r := incoming s i k true f (mode == .literal)
  let a ← r.letter
  if i.center.here.member && i.center.here.addr == (a.target:ℤ) then
    some (a,some (!k),r.bank)
  else none

def arrival (side : Bool) : Offer :=
  let get := addressed s mode i (!side)
  let age := get .age
  { age := age.map (fun a => a.1.posted)
    adj := age.any (fun a => a.1.adj)
    doomed := (get .doomed).map (fun a => a.1.flag)
    newborn := if mode == .literal then none else (get .newborn).map (fun a => a.1.flag)
    util := (get .util).map Prod.snd
    pay := (get .pay).map Prod.snd }

end Gacs.Paper.Uniform.Live




