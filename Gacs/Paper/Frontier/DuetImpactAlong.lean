module

public import Gacs.Paper.Frontier.DuetImpactFront

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Impact
open Seventeen.Locus
variable {O : ℤ} {D : Bool}

open Spine

/-- Pull the issued line back to one specified date. Between the
issue and birth calls the donor was a living member by 14.20. -/
theorem alongLine
    (row : RimTests j.A o y D a b)
    (front : ∀ l ≤ 120, FrontTests j.A (Spine.site j y D l) a b)
    (old : Heir j.fields (Seventeen.Locus.ray j.s y D) o (startRim j.s a) i t n)
    (cnt : n ≤ 120) (stop : t ≤ b)
    (warm : beginRim j.s a ≤ v) (done : v ≤ t) :
    ∃ l, i ≤ l ∧ l ≤ n ∧ belonging j.A o (Spine.site j y D l) v := by
  have law := j.protocol (Sprout.funds j)
  induction old with
  | @old i t _ present intact =>
    exact ⟨i,le_rfl,le_rfl,row.oldMember law cnt warm done stop present intact⟩
  | @child i n t u w grant _ _ _ parent ih =>
    rcases le_total w v with yes|before
    · exact ⟨i,le_rfl,by have := parent.distance.1;omega,grant.kept v ⟨yes,done⟩⟩
    rcases le_total v u with first|held
    · obtain ⟨l,lo,hi,mem⟩ := ih cnt (grant.prior.le.trans (grant.latest.trans stop)) first
      exact ⟨l,(Nat.le_succ _).trans lo,hi,mem⟩
    have give := parent.current.2
    have restore : Restored j.A (Spine.site j y D i) D u w t :=
      ⟨grant.prior,grant.early,grant.change,grant.grant,grant.latest,fun z h => (grant.kept z h).2⟩
    have aw : a < w := le_self_add.trans_lt (grant.first.trans grant.prior)
    have lim := parent.distance.1
    have run := (restore.parent j.ground law (front _ (by omega)) aw (grant.latest.trans stop)).1
    rw [row.back] at run
    refine ⟨i+1,Nat.le_succ _,lim,Spine.stillHere (a:=u) ?_ give⟩
    exact ⟨j.ground,held,fun _ d => run.live _ ⟨d.1,d.2.trans before⟩,
      fun _ d => run.tests _ ⟨d.1,d.2.trans before⟩⟩
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

