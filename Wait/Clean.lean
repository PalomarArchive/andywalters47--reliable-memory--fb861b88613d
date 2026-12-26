module

public import Wait.Mask
public import Wait.Through

/-! CLAUDE_1, 23 December 2026. §17.5. No old foreign stock on a column away from the strike, before,
during and after it. So such a column is one clean patch over the whole time. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage
open Stage.Doom
open Spine Spine.Passage.Chain
variable {oY : ℤ} {oA oV : Time}
variable {g : Goal} {j : MachineStage g} {o X : ℤ} {a b c t u w d₀ w₀ E₀ : Time} {i k : ℕ}

theorem dry_before (H : Between j oY oA oV u w) (hit : j.strike oY (leadIn j.s u) oV X c)
    (eq : b+19*j.s.high = c) (stop : b ≤ oV) : j.clearBand oY (leadIn j.s u) b := by
  intro z reach t lo up bad
  have near := (j.near_hit H.band hit ⟨reach,lo,up.trans (add_le_add_left stop _),bad⟩).2.2
  have pos := Damage.positive j.s
  rify at near up eq pos ⊢; linarith only [near,up,eq,pos]

theorem dry_after (H : Between j oY oA oV u w) (hit : j.strike oY (leadIn j.s u) oV X c)
    (E : Time) (stop : E ≤ oV) : j.clearBand oY (c+19*j.s.high) E := by
  intro z reach t lo up bad
  have pos := Damage.positive j.s
  have first := hit.2.1
  have near := (j.near_hit H.band hit ⟨reach,by
    rify at first lo pos ⊢; linarith only [first,lo,pos],up.trans (add_le_add_left stop _),bad⟩).2.1
  rify at near lo pos ⊢; linarith only [near,lo,pos]

/-- No old stock of the row's own label on [w₀,w], through the strike. -/
theorem fresh_all (init : j.startBirth) (H : Between j oY oA oV u w)
    (hit : j.strike oY (leadIn j.s u) oV X c)
    (after : j.clearBand oY t w) (bt : b ≤ t) (tb : t ≤ b+100*j.s.high)
    (oa : leadIn j.s u+5*j.s.high ≤ w₀) (room : w₀+10*j.s.high ≤ E₀) (ut : u ≤ t)
    (Eb : E₀ ≤ b) (bE : b < E₀+2*halfRead j.s) (row : cohort j.r j.h oY E₀)
    (spent : Spent (g:=g) j oY w₀ E₀) :
    ∀ k < j.s.Q, 30*(j.s.B:ℤ) ≤ |X-pitch j oY k| → ∀ z ∈ Set.Icc w₀ w,
      Twelve.colony (pitch j oY k) (atCell j.A ⟨pitch j oY k,z⟩).toHead = oY →
      ¬Mature (atCell j.A ⟨pitch j oY k,z⟩) (15000000*j.s.Q) := by
  have pos := Damage.positive j.s
  have half := Span.wide j
  intro k on off z date home old
  rcases le_total z E₀ with h|h
  · exact spent z ⟨date.1,h⟩ _ home old
  obtain ⟨l,ll⟩ := exists_add_of_le (show 2*j.s.high ≤ E₀ by
    rify at room pos ⊢; linarith only [room,pos,NNReal.coe_nonneg w₀])
  rw [add_comm] at ll
  have base : leadIn j.s u+2*j.s.high ≤ l := by
    rify at oa room ll pos ⊢; linarith only [oa,room,ll,pos]
  have floor : 2*j.s.high ≤ l := le_add_self.trans base
  have quiet := hit_columns H.band hit base (date.2.trans H.stop) k on off
  have col := j.quiet_column quiet floor
  have past : l+j.s.high < E₀ := by
    rify at ll pos ⊢; linarith only [ll,pos]
  have seen := j.quiet_see quiet floor (le_self_add.trans past.le) h
  by_cases near : z ≤ t+3*halfRead j.s
  · have span : z ≤ l+reachSpan j.s := by
      unfold reachSpan
      rw [mul_assoc]
      change _ ≤ l+10000000*halfRead j.s
      rify at near tb bE ll half pos ⊢; linarith only [near,tb,bE,ll,half,pos]
    have was := col.old_role (j.table (funds j)) j.orders span old (by
      change 15000000*j.s.Q ≤ 6*attribUnits*j.s.Q+3*delta+3
      rw [show attribUnits = 846302829 by decide]
      omega) past h seen
    exact was.2 (row.2 k on).2
  push Not at near
  have f := Strip.hit init H.band hit row (by
      rify at oa room pos ⊢; linarith only [oa,room,pos]) (Eb.trans bt) (by
      rify at tb bE half pos ⊢; linarith only [tb,bE,half,pos]) after
    (fun z h => H.link z ⟨h.1,h.2.trans H.stop⟩) ut H.stop (near.le.trans date.2) H.last
  refine f.spent z ⟨?_,date.2⟩ _ home old
  rify at near half pos ⊢; linarith only [near,half,pos]

/-- **One clean patch through the strike.** -/
theorem patch_through (init : j.startBirth) {q : j.RecoveryWindow} (H : Between j oY oA oV u w)
    (hit : j.strike oY (leadIn j.s u) oV X c) (A : Away oY oV q u i)
    (after : j.clearBand oY t w) (bt : b ≤ t) (tb : t ≤ b+100*j.s.high)
    (oa : leadIn j.s u+5*j.s.high ≤ w₀) (room : w₀+10*j.s.high ≤ E₀) (ut : u ≤ t)
    (Eb : E₀ ≤ b) (bE : b < E₀+2*halfRead j.s) (row : cohort j.r j.h oY E₀)
    (spent : Spent (g:=g) j oY w₀ E₀) : Phase.Flank.Side j oY true i w₀ w :=
  side_of_hit H.band hit oa H.stop A.lo A.hi (A.far X c hit) H.last
    (fresh_all init H hit after bt tb oa room ut Eb bE row spent)

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.dry_before
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.dry_after
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.patch_through
