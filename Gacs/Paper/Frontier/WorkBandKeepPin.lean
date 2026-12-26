module

public import Gacs.Paper.Uniform.LiveSame23
public import Gacs.Paper.Frontier.WorkBandScheduled

/-! §§18,19.5. An idle argument pin stays put through the actual concurrent mail and vote activity, for either value of the advance bit and arbitrary neighbouring liveness. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Cycle
open Stage.Pending Loading


open Caller.Field Loading Loading.Recheck
open Live.Parity.Height Live.Recover
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
    (b : Stretch j o lo hi pivot) (on : i < j.s.Q)


open Systematic

private theorem closed (z : Reading) (t : ℕ) (c : s.compute ≤ t)
    (y : Latch) (e : Bool → Offer) (o : Orders) :
    getBoth s z t y e o = o := by
  simp [getBoth,getSide,c]

theorem noChange (I : Ten.Input View) (adv : Bool) (cfg : Live.Config)
    (mem : I.center.head.member = true)
    (past : s.compute ≤ I.center.head.age) (future : I.center.head.age < s.process)
    (own : Systematic.watch k)
    (off : silentAt dec ((Systematic.visit s cfg I.center).compute
      (Live.clock s I.center.head.age)) k) :
    (issueWith dec s cfg I false adv).mail.narrow k = I.center.old.narrow k := by
  let V := Systematic.visit s cfg I.center
  let q := V.compute (Live.clock s I.center.head.age)
  have eq : (⟨s,I.center.head.addr,cfg.setup⟩ : Live.Visit).issue
      cfg.upperUtility I.center.head I.center.old.votes.order = q := by
    rw [Visit.issue,ite_eq_right (by exact fun e => future.not_ge e.1),ite_eq_left mem];rfl
  obtain ⟨(absent : q.leg = none),(basic : q.assign = id),order⟩ := off
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_late _ _ _ _ _ _ _ past]
  dsimp only [rawIssue]
  simp only [Live.Protection.before future]
  change weave I (Live.visible (narrowRow _ _ _) _) k = _
  simp only [eq,mem,ite_true,closed _ _ past,Gacs.Paper.Uniform.Live.Deck23.stage_late _ _ past,absent,basic,id_eq,carrying,
    Bool.false_and,Bool.false_eq_true,ite_false]
  have first : quiet (if (cfg.mode == .guarded) = true then Gacs.Paper.Uniform.Live.Deck23.lanesOf s (Live.ports I View.card) {}
      else Live.send s cfg.mode (Live.ports I View.card) {}) k := by
    split
    · exact Gacs.Paper.Uniform.Live.Deck23.silent _ _ own
    · exact Systematic.silent s cfg.mode (Live.ports I View.card) own
  have mail := first.hold own s I.center.head.age
  have free : quiet ((q.pending.map
      (fun u => scalarJob u ((q.pending.map dec).getD {}).narrow)).getD {}) k := by
    change quiet ((q.pending.map (fun u => scalarJob u (dec u).narrow)).getD {}) k at order
    cases e : q.pending <;> rw [e] at order <;> exact order
  simp only [weave,Live.visible,narrowRow,Live.merge,Live.mirror,mail.1,mail.2,free.1,free.2,ite_self,
    Option.filter_none]
  simp [own.stored,actBit,screen]
end Cycle

end
end Gacs.Paper.Frontier.WorkBand
