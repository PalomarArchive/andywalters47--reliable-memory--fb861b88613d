module

public import Gacs.Paper.Frontier.Rack23
public import Gacs.Paper.Frontier.CallerPeers
public import Gacs.Paper.Frontier.CallerFullPort
public import Gacs.Paper.Uniform.LiveLink23
public import Gacs.Paper.Frontier.ReceiptBusCompute

/-! §18.1. The utility rail of every real call before Compute, for any occupied cell.
A neighbour of any live kind is seen with its own stored bits; a hidden one shows none. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Rail23
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open Gacs.Paper.Uniform.Live.Desk.Wave.Line23 (Lit)
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 400000

theorem rawShown {s : Level} {b : ℕ} (q : Ten.Input (Live.Cell s b)) (r : Bool)
    (live : (q.side r).raw.2.kind.live) :
    ((Live.looks q).side r).head.live = true ∧ ((Live.looks q).side r).old = (q.side r).scalar := by
  have same : (Control.masked (Live.ports q Live.Cell.raw)).side r = (q.side r).raw := ite_eq_left live
  change (examine (q.side r) ((Control.masked (Live.ports q Live.Cell.raw)).side r)
    (decide ((Control.masked (Live.ports q Live.Cell.raw)).side r).2.kind.live)).head.live = true ∧
    (examine (q.side r) ((Control.masked (Live.ports q Live.Cell.raw)).side r)
    (decide ((Control.masked (Live.ports q Live.Cell.raw)).side r).2.kind.live)).old = _
  rw [same,decide_eq_true live]
  exact ⟨decide_eq_true live,rfl⟩

/-- A letter in a card's rack means the card is a shown one. -/
theorem lit (P : Tower) (n : ℕ) (q : Ten.Input (P.floor n).S) : Lit (Caller.Field.portsAt P n q) := by
  have main : ∀ {s : Level} {b : ℕ} (c : Live.Cell s b) (d : Control.S s) (k l : Bool) (f : Live.Field) z,
      (examine c d (decide d.2.kind.live)).old.rack k l f = some z →
      (examine c d (decide d.2.kind.live)).head.live = true := by
    intro s b c d k l f z h
    by_cases on : d.2.kind.live
    · rw [decide_eq_true on]; exact decide_eq_true on
    rw [decide_eq_false on] at h
    cases h
  intro d k l f z h
  cases n with
  | zero => exact main _ _ k l f z h
  | succ n => exact main _ _ k l f z h

/-- Any occupied neighbour is seen with its own stored bits. -/
theorem shown (P : Tower) (n : ℕ) (q : Ten.Input (P.floor n).S) (d : Bool)
    (live : (P.cell n (q.side d)).2.kind.live) :
    ((Caller.Field.portsAt P n q).side d).head.live = true ∧
      ((Caller.Field.portsAt P n q).side d).old.narrow = (Caller.bank P n (q.side d)).narrow ∧
      ((Caller.Field.portsAt P n q).side d).old.rack = (Caller.bank P n (q.side d)).rack ∧
      ((Caller.Field.portsAt P n q).side d).head.addr = (P.cell n (q.side d)).2.core.val.addr.val := by
  cases n with
  | zero =>
    have e : (q.side d).2 = false := by
      apply Bool.eq_false_iff.mpr
      intro bad
      erw [Tower.cell,ite_eq_left bad] at live
      exact (show ¬(Kind.vac : Kind).live by simp [Kind.live]) live
    erw [Tower.cell,e] at live
    erw [Tower.cell,Caller.bank,e]
    let w := neighborhood P.low (Caller.triple P q)
    let u := Physical.old w
    have q₀ : w.side d = siteLetter P.low (q.side d).1 := by cases d <;> rfl
    have yes : (w.side d).1.2.kind.live := by rw [q₀]; exact live
    have h := rawShown u d yes
    have side : (u.side d).scalar = Physical.memory (siteLetter P.low (q.side d).1).2 := by
      change Physical.memory (if (w.side d).1.2.kind.live then (w.side d).2 else _) = _
      rw [ite_eq_left yes,q₀]
    rw [side] at h
    refine ⟨h.1,congrArg Memory.narrow h.2,congrArg Memory.rack h.2,?_⟩
    have same : (Control.masked (Live.ports u Live.Cell.raw)).side d = (u.side d).raw := ite_eq_left yes
    change ((Control.masked (Live.ports u Live.Cell.raw)).side d).2.core.val.addr.val = _
    rw [same]
    change (w.side d).1.2.core.val.addr.val = _
    rw [q₀]; rfl
  | succ n =>
    let x := Caller.upper P n q
    let w := Live.Access.input x.blur
    obtain ⟨hue,e⟩ := Caller.upper_seen q d live
    have r : (w.side d).raw.2 = (x.blur.data.side d).2.1 := by cases d <;> rfl
    have c : (w.side d).raw.2.kind.live := by rw [r,e]; exact live
    have h := rawShown w d c
    let aux (z : Upper.Raw (P.lev n) (P.slots n)) :=
      Nat.ofBits (((P.slots n).bus (P.lev n)).utilityOfAux z.2.2)
    let center (z : Upper.Raw (P.lev n) (P.slots n)) :=
      Store.load (P.lev (n+1)) (fun _ _ => false)
        (Table.high Access.Local (aux z) / Boot.base x / Boot.base x)
    have back : (w.side d).scalar.narrow = (center (x.blur.data.side d)).narrow := by
      cases d <;> rfl
    have back' : (w.side d).scalar.rack = (center (x.blur.data.side d)).rack := by
      cases d <;> rfl
    refine ⟨h.1,(congrArg Memory.narrow h.2).trans ?_,(congrArg Memory.rack h.2).trans ?_,?_⟩
    · rw [back,e]; rfl
    · rw [back',e]; rfl
    have same : (Control.masked (Live.ports w Live.Cell.raw)).side d = (w.side d).raw := ite_eq_left c
    change ((Control.masked (Live.ports w Live.Cell.raw)).side d).2.core.val.addr.val = _
    rw [same,r,e]; rfl

end

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Mail
open Stage Stage.Ballot Caller Caller.Field Rack23
open Gacs.Paper.Uniform.Live.Desk.Wave.Line23
set_option maxRecDepth 4600
set_option maxHeartbeats 400000

/-- §18.1. Through the whole of Compute a raw link rail still follows the staged orders. -/
theorem late_copy {s : Level} {r : ℕ} (v : Ten.Input View) (scale : Height.Scale s.plan r)
    (addr : v.center.head.member = true → Wave.inside s v.center.head.addr)
    (age : v.center.head.age < s.process) (aux : ℕ) (adv same : Bool) {k : ℕ}
    (mark : MailTime.Reserve.Bus.OnLink k) :
    (issueWith Recover.Receiver.program s ⟨.guarded,305,aux⟩ v false adv same).mail.narrow k =
      Live.Caller.copyLane v (Deck23.stage s v) k := by
  rw [Deck23.issue_other (free := Or.inr (Or.inr (by unfold MailTime.Reserve.Bus.OnLink at mark; omega)))]
  dsimp only [rawIssue]
  simp only [Live.Protection.before age]
  cases member : v.center.head.member with
  | true =>
    have eq : ((⟨s,v.center.head.addr,305⟩ : Visit).issue aux v.center.head v.center.old.votes.order) =
        (⟨s,v.center.head.addr,305⟩ : Visit).compute (Live.clock s v.center.head.age) := by
      rw [Visit.issue,ite_eq_right (fun h => age.not_ge h.1),ite_eq_left member]
    rw [eq]
    exact MailTime.Reserve.Bus.unchanged (s:=s) mark
      (MailTime.Reserve.Bus.beforeProcess (v:=⟨s,v.center.head.addr,305⟩) mark (addr member) scale _)
      (Recover.Receiver.computeScope _ _) v (Deck23.stage s v) adv _
  | false =>
    have eq : ((⟨s,v.center.head.addr,305⟩ : Visit).issue aux v.center.head v.center.old.votes.order) =
        Live.blank := by
      rw [Visit.issue,ite_eq_right (fun h => age.not_ge h.1),member]; rfl
    rw [eq]
    simp [Live.blank,carrying,Live.Caller.copyLane,narrowRow,
      show (Reading.guarded == Reading.guarded) = true from rfl]

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {x : ℤ} {u t : Time}

/-- The utility rail after one real call, at any age before Process. -/
theorem railStep (call : PhysicalRead j.A x u t)
    (live : (a.frame.cell j.n (j.h x t)).2.kind.live)
    (inside : (a.frame.cell j.n (j.h x u)).2.kind = .member →
      Wave.inside (a.frame.lev j.n) (a.frame.cell j.n (j.h x u)).2.core.val.addr.val)
    (young : ageAt j x u < (a.frame.lev j.n).process) (k l b : Bool) :
    (Caller.bank a.frame j.n (j.h x t)).narrow (Slot.box (Slot.link k l false) b) =
      Relay23.value k (Caller.bank a.frame j.n (j.h x u)).narrow
        ((Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x u)).side (!k)).old.narrow
        ((Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x u)).side k).old.narrow
        ((Pace23.step (Pace23.atLevel (a.frame.lev j.n)) (wipeView (rowAt a j x u)) k l).write k l {})
        (Slot.box (Slot.link k l false) b) := by
  have st := stages (a.frame.lev j.n)
  have late : ageAt j x u ≠ (a.frame.lev j.n).U-1 := by omega
  obtain ⟨adv,⟨head,old⟩,bits⟩ := preciseStep (n:=j.n) a call.called live late
  refine (bits _ (by cases k <;> cases l <;> cases b <;> decide)).trans ?_
  have day : (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x u)).center.head.age <
      (a.frame.lev j.n).process :=
    lt_of_eq_of_lt (congrArg Face.age head) young
  have place : (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x u)).center.head.member = true →
      Wave.inside (a.frame.lev j.n)
        (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x u)).center.head.addr := by
    intro m
    exact (congrArg (Wave.inside (a.frame.lev j.n)) (congrArg Face.addr head)).mpr
      (inside (of_decide_eq_true ((congrArg Face.member head).symm.trans m)))
  have scale : Height.Scale (a.frame.lev j.n).plan a.degree := a.scale
  refine (Gacs.Paper.Uniform.Live.Desk.Wave.Line23.link_of_copy (s:=a.frame.lev j.n)
    (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x u))
    Live.Recover.Receiver.program ⟨.guarded,305,utility (a.frame.lev j.n).next⟩ (lit _ _ _) adv false k l b
    (late_copy _ scale place day _ adv false (MailTime.Reserve.Bus.onLink k l b))).trans ?_
  exact congrArg (fun m : Memory => Relay23.value k m.narrow _ _ _ _) old

#print axioms shown
#print axioms railStep
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Rail23
