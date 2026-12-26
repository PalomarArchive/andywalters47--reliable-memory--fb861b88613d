module

public import Gacs.Paper.Frontier.GuardPrintDir
public import Gacs.Paper.Frontier.GuardPrintErased
public import Gacs.Paper.Time19.ClockCopy

@[expose] public section

namespace Gacs.Paper.Frontier.GuardPrint
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending Stage.Ballot WorkBand WorkBand.Cycle
open scoped Classical Control ENNReal
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000

open Gacs.Paper.Control
variable {s : Level}
private theorem noWake (i : Ten.Input (S s)) (k : Kind) (h : k ≠ .latent) (b : Bool) :
    (receive i b k (germStart i)).kind ≠ .latent := by
  unfold receive
  split
  · split
    · dsimp only
      split
      · exact h
      · exact (by decide : Kind.germ ≠ .latent)
    exact (by decide : Kind.germ ≠ .latent)
  exact (by decide : Kind.vac ≠ .latent)
private theorem notAsleep (i : Ten.Input (S s)) (no : i.center.2.death.dying = false) :
    (dormant i).kind ≠ .latent := by
  have otherH : (other i).kind ≠ .latent := by
    rw [other_fresh i no]
    unfold plainOther
    simp only [no,Bool.false_eq_true,false_and,ite_false]
    repeat' first | exact noWake _ _ (by decide) _ | exact (by decide : Kind.germ ≠ .latent) | split
  have taken (b : Bool) (q : Seventeen.offer (read i) b) :
      (takeMember i b q).kind ≠ .latent := by
    rw [takeMember,ite_eq_left no]
    exact (by decide : Kind.germ ≠ .latent)
  unfold dormant
  rw [ite_eq_left no]
  split
  · exact (by decide : Kind.germ ≠ .latent)
  unfold prefer
  split
  · exact taken _ _
  split
  · exact taken _ _
  exact otherH

private theorem latentFlag (i : Ten.Input (S s)) (ok : i.center.2.kind ≠ .vac)
    (p : Control.Pure i) (l : (change i).kind = .latent) :
    (change i).death.dying = true := by
  by_cases y : i.center.2.kind = .latent
  · have bit : i.center.2.death.dying = true := by
      apply Bool.eq_true_of_not_eq_false
      intro no
      rw [change,ite_eq_right ok,ite_eq_left y] at l
      exact notAsleep i no l
    have aux {e : Edit s} (h : Wake i e) (lat : e.kind = .latent) : e.death.dying = true := by
      cases h with
      | hold => exact bit
      | expand _ _ _ _ _ _ _ c => exact False.elim (c.1.2 lat)
      | start => exact False.elim (Kind.noConfusion (show Kind.germ = .latent from lat))
      | gone => exact False.elim (Kind.noConfusion (show Kind.vac = .latent from lat))
      | member => exact False.elim (Kind.noConfusion (show Kind.member = .latent from lat))
    exact aux (change_latent i p y) l
  rw [change,ite_eq_right ok,ite_eq_right y,living] at l ⊢
  cases E : timerOut i with
  | none =>
    by_contra! b
    have no : i.center.2.death.dying = false := Bool.eq_false_iff.mpr b
    unfold timerOut at E
    split at E
    · simp [Fourteen.next,Fourteen.killNow,no] at E
    contradiction
  | some d =>
    rw [E] at l
    dsimp only at l ⊢
    by_cases cut : Control.ending i
    · rw [ite_eq_left cut,Control.finish] at l ⊢
      by_cases dead : Control.terminal i
      · rw [ite_eq_left dead]; rfl
      rw [ite_eq_right dead] at l
      exact False.elim (Kind.noConfusion (show Kind.member = .latent from l))
    rw [ite_eq_right cut] at l
    exact False.elim (y l)

theorem realDying (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (init : j.startBirth)
    (e : j.Task) (s : Shelter.Slice)
    (l : (j.U.Tr (Shelter.arg g e s)).1.kind = .latent) :
    (j.U.Tr (Shelter.arg g e s)).1.death.dying = true := by
  let i := Shelter.arg g e s
  have old : i.center.2.1.kind ≠ .vac := by
    rw [show i.center = _ from Shelter.arg_center g e init s,←e.before.2.2]
    exact e.event.2.1
  have live {q : Level} {m : Upper.Sizes} {P : Nine.Rules} {F : Nine.Params}
      (x : Ten.Input (Upper.Raw q m)) (h : x.center.2.1.kind ≠ .vac)
      (w : (Upper.rule m P F x).1.kind = .latent) :
      (Upper.rule m P F x).1.death.dying = true := by
    rw [Upper.rule_head,put_kind,Control.step,update,commit_kind] at w
    rw [Upper.rule_head,put_death,Control.step,update,Control.commit,ite_eq_right (by rw [w];decide)]
    exact latentFlag (Control.masked (Upper.select x)) h (masked_pure _) w
  let a := Assembly.receiver.design g
  exact live (q:=j.s) (m:=a.slots j.n) (P:=a.program.rules) (F:=a.args j.n) i old l


end
end Gacs.Paper.Frontier.GuardPrint

namespace Gacs.Paper.Frontier.GuardPrint
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending Stage.Ballot WorkBand WorkBand.Cycle
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Control ENNReal Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000

open Time19 Stage.WindowCost Stage.WindowCost.LiveWindow FinishSpan
open WorkBand.Loading Ribbon
/-- Vacancy of the actual input forces unanimous retirement. The
required terminal rules that out on a restored occupied passage. -/
theorem filled : Filled := by
  intro g j e h init live _ p _ _ _ gone
  let a := Ribbon.receiver305 g
  have b := openEnough g j e h p
  have room := Assembly.receiver.room g
  have date : e.u ≤ h := le_self_add.trans p.elapsed
  have data := actualFeeds a j b
  have bye : Doom.agreed j e.x h :=
    fun _ on => (retire a j b data on).trans (decide_eq_true (.inl gone))
  have pos : 0 < (Nineteen.lookback j.s:Time) := by
    have := (stages j.s).1
    have := (scales_pos j.s.plan.large j.s.n).2.2
    unfold Nineteen.lookback
    positivity
  exact expiry j e b room init date p.stop p.paid p.dry bye
    ⟨_,le_rfl,lt_add_of_pos_right _ pos,liveTerminal g e init live⟩
#print axioms filled

end
end Gacs.Paper.Frontier.GuardPrint
