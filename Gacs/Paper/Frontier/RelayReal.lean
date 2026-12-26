module

public import Gacs.Paper.Uniform.LiveSame23
public import Gacs.Paper.Frontier.RelayOperand

/-! §19.3. A scheduled adjacent job reads the real member memory
and live peer under the guard from the current passage. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading.Adj
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot


def Wires : Prop :=
  ∀ (s : Level) (i k : ℕ) (d : Bool) (I : Ten.Input View) (base : Orders),
    let u := need s i k d
    let j := Live.Recover.Receiver.program u
    let h := fun b => (I.side b).head.live
    weave I (Live.visible (narrowRow base j (some u)) h) (Live.Ribbon.arg d) =
      actBit (visibleRead I)
        (I.center.old.narrow (Live.Ribbon.arg d)) (RelayVote.gate s.Q i k (rowRail d) (Live.Ribbon.arg d))

open Caller.Field
set_option maxHeartbeats 900000 in
theorem realizes (wires : Wires) : InstallGoal := by
  intro g K a δ j o lo hi pivot r d p i on u t lower upper act k lt age
  have before := act.before.le
  have tm : u ∈ Set.Icc lo hi := ⟨lower.le,before.trans upper⟩
  have body := (p.strip.rows _ tm).2.2 _ on
  have kept : (j.cell (j.h (point j o i) t)).2.kind = .member :=
    ((p.strip.rows _ ⟨lower.le.trans before,upper⟩).2.2 _ on).2
  obtain ⟨aux,adv,I,⟨head,old⟩,side,effect⟩ :=
    fromLine a j act kept (Ballot.notCut p.strip on p.time _ tm)
  have agree : aligned a j I o i u := capture a j p on tm old side
  have mem : I.center.head.member = true := by rw [head];exact decide_eq_true body.2
  have coord : I.center.head.addr = ↑i := by rw [head];exact Caller.pitch a j (p.strip.rows _ tm) on
  have tick : I.center.head.age = heightAt j o i u := by rw [head];rfl
  have h := scheduled p.room i lt age
  let cfg : Live.Config := ⟨.guarded,305,aux⟩
  have job : Live.Caller.selected j.s cfg I = {pending := some (need j.s i k d)} := by
    rw [Live.Caller.selected,coord,Visit.issue]
    dsimp only
    rw [ite_eq_right (by rw [tick];exact fun e => h.2.1.not_ge e.1),ite_eq_left mem,tick]
    exact h.2.2
  refine Eq.trans (effect (Live.Ribbon.arg d) (by cases d <;> decide)) ?_
  refine Eq.trans ?_ (gated (k:=k) a j d on agree)
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_late _ _ _ _ _ _ _ (by rw [tick]; exact h.1)]
  change weave I (Live.visible (Live.Protection.route _ _ ⟨j.s,I.center.head.addr,305⟩ I.center.head _ (narrowRow _
    (((Live.Caller.selected j.s cfg I).pending.map Live.Recover.Receiver.program).getD {})
    (Live.Caller.selected j.s cfg I).pending)) (fun b => (I.side b).head.live)) _ = _
  rw [Live.Protection.before (show I.center.head.age < j.s.process by rw [tick];exact h.2.1)]
  rw [job]
  exact wires j.s i k d I _

end
end Gacs.Paper.Frontier.WorkBand.Loading.Adj