module

public import Gacs.Paper.Frontier.ReceiptTouch

/-! §18.1. Identify the exact sending column seen at a real switching call, on an arbitrary tested pair of member lives. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ) {x y : ℤ} {w u v t lo hi : Time} {k l : Bool} {f : Live.Field}

def addr (x : ℤ) (t : Time) := (j.cell (j.h x t)).2.core.val.addr.val

structure Column (x : ℤ) (lo hi : Time) (i : ℤ) : Prop where
  run : MemberRun j.A x lo hi
  place : ∀ t ∈ Set.Icc lo hi, addr a j x t = i

variable {i m : ℤ}

structure Sees (p : Ten.Input Card) (k : Bool) (i m : ℤ) (rack : Rack) : Prop where
  atHome : p.center.here.member = true
  live : p.center.here.live = true
  sender : p.center.here.addr = i
  neighbor : (p.side k).here.live = true
  there : (p.side k).here.addr = m
  rackEq : (p.side k).mail = rack

private theorem readNeighbor (P : Tower) (n : ℕ) (p : Ten.Input (P.floor n).S)
    (k : Bool) (live : (P.cell n (p.side k)).2.kind = .member) :
    ((Caller.Field.portsAt P n p).side k).head.addr =
      (P.cell n (p.side k)).2.core.val.addr.val ∧
    ((Caller.Field.portsAt P n p).side k).old.rack = (Caller.bank P n (p.side k)).rack := by
  cases n with
  | zero => exact Loading.Post.footprint P p k live
  | succ n => exact Loading.Post.upperprint P p k live

/-- Two touching columns of one color: the adjacency bit is high. -/
theorem touches (issuer : Column a j x lo hi i) (peer : Column a j y lo hi m)
    (place : Gap15.near j.A x k = y) (first : lo ≤ u) (last : t ≤ hi)
    (r : PhysicalRead j.A x u t) (hue : (j.data x u).core.val.color = (j.data y u).core.val.color) :
    (sight a j x u).adjacent k = true := by
  subst place
  have now : u ∈ Set.Icc lo hi := ⟨first,r.before.le.trans last⟩
  have active := issuer.run.live _ now
  have side := peer.run.live _ now
  have adj : (Fourteen.ports j.M.L (Caller.Field.readAt a j x u)).adjacent k = true :=
    (j.contact_at active side (issuer.run.tests u now)).1 hue
  have source : (Caller.Field.readAt a j x u).side k = j.h (Gap15.near j.A x k) u :=
    j.raw_at active side (issuer.run.tests u now)
  refine actualAdj a.frame (n:=j.n) (Caller.Field.readAt a j x u) k active (source.symm ▸ side) ?_ adj
  rw [source]
  exact hue

theorem sights (issuer : Column a j x lo hi i) (peer : Column a j y lo hi m)
    (place : Gap15.near j.A x k = y) (first : lo ≤ u) (last : t ≤ hi)
    (r : PhysicalRead j.A x u t) :
    Sees (sight a j x u) k i m (box a j (j.h y u)) := by
  have now : u ∈ Set.Icc lo hi := ⟨first,r.before.le.trans last⟩
  have later : t ∈ Set.Icc lo hi := ⟨first.trans r.before.le,last⟩
  have active := issuer.run.live _ now
  have side : Seventeen.member j.A (Gap15.near j.A x k) u := place.symm ▸ peer.run.live _ now
  have source : (Caller.Field.readAt a j x u).side k = j.h y u := by
    have h := j.raw_at active side (issuer.run.tests u now)
    rw [place] at h
    exact h
  have live : (a.frame.cell j.n ((Caller.Field.readAt a j x u).side k)).2.kind = .member :=
    source.symm ▸ peer.run.live _ now
  have up := actualLive a.frame (n:=j.n) (Caller.Field.readAt a j x u) k live
  obtain ⟨rank,bank⟩ := readNeighbor a.frame j.n (Caller.Field.readAt a j x u) k live
  rw [source] at rank bank
  have localHead := (oldRack a j r (issuer.run.live _ later)).2
  have c : (j.cell (j.h x u)).2.core.val.kind = .member := active
  refine ⟨?_,?_,?_,up,rank.trans (peer.place _ now),bank⟩
  · rw [localHead];exact decide_eq_true c
  · rw [localHead]
    show decide (j.cell (j.h x u)).2.core.val.kind.live = true
    rw [c]; rfl
  rw [localHead]
  exact issuer.place _ now

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

