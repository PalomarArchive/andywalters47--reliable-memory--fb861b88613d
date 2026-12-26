module

public import Gacs.Paper.Uniform.LiveSame23
public import Gacs.Paper.Frontier.LiftSpent

/-! §19.13 → §19.5. The same two narrow pins survive a germ's
late nonmember calls, including Finish. Calls of young members can
follow immediately with either advance bit and arbitrary old mail. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Start.LiftSlot
open Twelve Thirteen Gacs.Paper.Uniform Live Live.Parity
open Strong (Word)
open scoped Classical
noncomputable section
variable {s : Level} {t i n r : ℕ} {b : Bool}
open Ribbon Height
set_option maxRecDepth 3200
set_option maxHeartbeats 900000
open Live.Recover
variable {x : Ten.Input View}

theorem finishing (cfg : Live.Config) (cross adv : Bool) (mem : x.center.head.member = false)
    (other : Rain.due ⟨s,x.center.head.addr,cfg.setup⟩ x.center.head = false)
    (late : s.process + elapsed ⟨s,x.center.head.addr,cfg.setup⟩ ≤ x.center.head.age)
    (d : Bool) :
    (issueWith Emergence.program s cfg x cross adv).mail.narrow (Slot.box Slot.util d) =
      x.center.old.narrow (Slot.box Slot.util d) := by
  let q := (⟨s,x.center.head.addr,cfg.setup⟩ : Visit).issue cfg.upperUtility
    x.center.head x.center.old.votes.order
  obtain ⟨(empty : q.leg = none),(fixed : q.assign = id),free⟩ := inactive cfg mem other late
  have z : (q.pending.map
      (fun u => scalarJob u ((q.pending.map Emergence.program).getD {}).narrow)).getD {} =
      ({} : Orders) := by
    change (q.pending.map (fun u => scalarJob u (Emergence.program u).narrow)).getD {} = _ at free
    cases e : q.pending <;> rw [e] at free <;> exact free
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_none _ _ _ _ _ _ _ mem]
  dsimp only [rawIssue]
  rw [Live.Protection.absent mem]
  change weave x (Live.visible (narrowRow _ _ q.pending) _) _ = _
  unfold q at empty fixed z ⊢
  simp only [mem,Bool.and_false,Bool.false_eq_true,ite_false,empty,fixed,carrying,id_eq,narrowRow,z]
  refine spare _ x d ?_
  split
  · rw [Gacs.Paper.Uniform.Live.Deck23.stage_none _ _ mem]
    exact Gacs.Paper.Uniform.Live.Deck23.silent _ _ (watched d)
  exact Systematic.silent s cfg.mode (ports x View.card) (watched d)

/-- A segment across the germ to member switch. Only the local
clock, kind, crossing and actual instruction are specified. -/
inductive Chain (s : Level) (old : Thread) : Thread → Prop where
  | initial : Chain s old old
  | late (x : Ten.Input View) (cfg : Live.Config) (cross adv : Bool)
      (nonmember : x.center.head.member = false)
      (other : Rain.due ⟨s,x.center.head.addr,cfg.setup⟩ x.center.head = false)
      (age : s.process + elapsed ⟨s,x.center.head.addr,cfg.setup⟩ ≤ x.center.head.age)
      (prior : Chain s old x.center.old.narrow) :
      Chain s old (issueWith Emergence.program s cfg x cross adv).mail.narrow
  | young (x : Ten.Input View) (cfg : Live.Config) (adv : Bool)
      (mode : cfg.mode = .guarded) (member : x.center.head.member = true)
      (age : x.center.head.age < s.compute)
      (prior : Chain s old x.center.old.narrow) :
      Chain s old (issueWith Emergence.program s cfg x false adv).mail.narrow

theorem Chain.kept {old new : Thread} (steps : Chain s old new) (d : Bool) :
    new (Slot.box Slot.util d) = old (Slot.box Slot.util d) := by
  induction steps with
  | initial => rfl
  | late x cfg cross adv n z h _ ih => exact (finishing cfg cross adv n z h d).trans ih
  | young x cfg adv m k h _ ih => exact (fresh cfg x adv m k h d).trans ih

end
end Gacs.Paper.Frontier.Start.LiftSlot
