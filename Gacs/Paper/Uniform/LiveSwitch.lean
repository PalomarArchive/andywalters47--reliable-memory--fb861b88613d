module

public import Gacs.Paper.Uniform.LiveDeck23
public import Gacs.Paper.Uniform.LiveProtect
public import Gacs.Paper.Uniform.LiveFence
public import Gacs.Paper.Uniform.LiveMask
public import Gacs.Paper.Uniform.LivePorts
public import Gacs.Paper.Control.Output

/-! I → F and L. One executable local update at the interfaces
of Cpt.Output and the pending wide coding stages. It computes the
per-address vote, scalar mail and bulk command from the same old
masked triple as the active Control step. Missing wide coding and
the literal template realization are separate obligations. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve
open scoped Control

/-- Simultaneous updates: the only argument beyond the old
fields is the fact that the actual living edit has crossed
its paid Finish into a member. It is derived in switch. -/
def rawIssue (codec : Need → Rows) (s : Level) (cfg : Config) (i : Ten.Input View) (crossing : Bool) (advance : Bool := true) (same : Bool := false) : Effect :=
  let x := i.center
  let h := x.head
  let v : Visit := ⟨s,h.addr,cfg.setup⟩
  let q := v.issue cfg.upperUtility h x.old.votes.order
  let pre := ports i View.card
  let packet := arrival s cfg.mode pre
  let base := send s cfg.mode pre {}
  let moves := if cfg.mode == .guarded then Deck23.stage s i else
    if h.member then getBoth s cfg.mode h.age x.old.latch packet base else base
  let sub := carrying s i q.leg (q.assign moves) advance
  let o := if h.member then hold s h.age sub.2 else sub.2
  let endOps := if crossing && h.member then finish o else o
  let jobs := (q.pending.map codec).getD {}
  let seen := fun j => (i.side j).head.live
  let last := Frontier.Binary.width s.next + cfg.upperUtility
  let narrow := visible (Protection.route last codec v h x.old.votes.order
    (narrowRow endOps jobs q.pending)) seen
  let broad := visible (merge endOps jobs.wide) seen
  let snap := if crossing then {} else if h.member then
      armedHear s cfg.mode h.age x.old.latch packet else if cfg.mode == .guarded then {} else x.old.latch
  let staged := if cfg.mode == .guarded then Deck23.rack s i same else fencedRack s cfg.mode pre
  let e := sample v x
  let out : Memory :=
    { fresh := if crossing then !h.member else x.old.fresh
      latch := snap
      rack := staged
      courier := sub.1
      votes := collect s cfg.upperUtility (ports i View.out)
      drawn := !crossing && e.1
      retained := !crossing && e.2
      narrow := weave i narrow }
  ⟨vote s x.out x.result,out,broad,q.pending⟩

/-- The receiver patches the latch and the narrow bits of the raw reply. -/
def issueWith (codec : Need → Rows) (s : Level) (cfg : Config) (i : Ten.Input View) (crossing : Bool) (advance : Bool := true) (same : Bool := false) : Effect :=
  Seal23.patch s.Q (Seal23.spacing s) s cfg i (Deck23.tap s i (Deck23.heard i)) crossing
    (rawIssue codec s cfg i crossing advance same)

def issue := issueWith (fun _ => {})

structure Cell (s : Level) (k : ℕ) where
  raw : Control.S s
  scalar : Memory
  tape : Nine.Full k

/-- At the late writer only an arm uses its carried sender tone.
The member, germ and dormant projections retain their physical color. -/
def printTone {s : Level} (d : Control.D s) :=
  if 2 < d.kind.strength ∧ d.kind.strength < 7 then d.core.val.dominant
  else d.core.val.color

theorem printTone_nonmember {s : Level} {d : Control.D s} (live : d.kind.live)
    (nm : d.kind ≠ .member) :
    printTone d = if d.kind = .germ then d.core.val.color else d.core.val.dominant := by
  unfold printTone
  cases h : d.kind with
  | channel r | growth r => cases r <;> rfl
  | _ => simp_all [Kind.live,Kind.strength]

def examine {s : Level} {k : ℕ} (c : Cell s k) (d : Control.S s) (shown : Bool) : View :=
  let m := if shown then c.scalar else {}
  ⟨face d.2 m.fresh,m,shown && decide (c.tape 1 = Nine.binaryLetter true),d.1,d.2.result,printTone d.2,d.2.marchWait.val⟩

def looks {s : Level} {k : ℕ} (i : Ten.Input (Cell s k)) : Ten.Input View :=
  let u := Control.masked (ports i Cell.raw)
  ⟨examine i.center u.center true,fun j =>
    examine (i.side j) (u.side j) (decide (u.side j).2.kind.live),u.adjacent⟩

structure Reply (s : Level) where
  control : Control.D s
  effect : Effect

/-- Exactly the raw switch, including the approval of the cut
and all donor/activation checks. Never authorize a service just
from the last nominal age. -/
def switchWith (codec : Need → Rows) {s : Level} {k : ℕ} (cfg : Config) (i : Ten.Input (Cell s k)) : Reply s :=
  let raw := ports i Cell.raw
  let u := Control.masked raw
  let d := Control.step s raw
  let cut := decide (Control.ending u ∧ d.kind = .member ∧ d.core.val.age.val = 0)
  let advance := decide (d.kind ≠ .vac ∧ d.core.val.age.val ≠ u.center.2.core.val.age.val)
  let same := decide (d.kind ≠ .vac ∧ d.core.val.addr.val = u.center.2.core.val.addr.val)
  let a := issueWith codec s cfg (looks i) cut advance same
  ⟨Control.put d a.vote,a⟩

/-- The no-codec call exposes the pending stage. A nonempty
Need is not a successful encoding or a theorem of delivery. -/
def switch {s : Level} {k : ℕ} (cfg : Config) (i : Ten.Input (Cell s k)) : Reply s :=
  switchWith (fun _ => {}) cfg i

def updateBranch (s : Level) (x : Face) :=
  x.germ && decide (0 ≤ x.addr ∧ x.addr < s.Q)

/-- The two active tags differ only in their local 19.7
instruction (Update versus Refresh). A vacant output always
gets the dedicated wipe tag. -/
def order (t : Level) {k : ℕ} (cfg : Config) (i : Ten.Input (Cell t.next k)) :=
  let r := switch cfg i
  if r.control.kind = .vac then 1
  else r.effect.orders.emit t + (updateBranch t.next (looks i).center.head).toNat

end Gacs.Paper.Uniform.Live

