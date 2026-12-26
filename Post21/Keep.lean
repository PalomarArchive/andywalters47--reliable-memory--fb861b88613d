module

public import Spent21.Capture
public import Post21.Route
public import Post21.Settlement
public import Post21.Edition

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Post
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d : Time} {scar : Fin 2 → ℕ}

namespace Route
variable (route : Route j e c X z x b)
include route

/-- Settlement on the actual machine, followed immediately by the corresponding
first-packet argument. The latest stamp rules out a long unobserved interval. -/
theorem short (seed : Seed j e.x b e.v a w dye) :
    e.v < w+(j.s.compute:Time)*j.s.low := by
  by_contra! long
  obtain ⟨q,n,stock⟩ := seed.lastStock route.owner (Route.now e) seed.late
  obtain ⟨k,bk,limit,soon,candidate,full⟩ :=
    seed.settledCandidate route.init route.owner (Route.now e) stock long route.reserve
  have cost : attribSpan j.s ≤ j.s.next.high :=
    le_add_self.trans (history_paid (Sprout.funds j))
  have next : reachSpan j.s ≤ j.s.next.high :=
    le_self_add.trans ((inside_full j.s).trans cost)
  have budget : k ≤ b+j.s.next.high := by
    apply (limit.trans (stockEnd stock)).trans
    apply add_le_add_right
    refine le_trans ?_ next
    unfold reachSpan
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) zero_le
  obtain ⟨u,bu,uk,cap⟩ := relativeCapture route.owner bk budget candidate full
  exact route.last.final u (route.late.trans_le bu) (uk.trans_lt (soon.trans_le long)) cap

theorem seed (quote : b = a+1200*halfRead j.s) (date : w+1033*halfRead j.s = b)
    (voted : Splice.Voted j e.x a w dye) : Seed j e.x b e.v a w dye := by
  have size := Glass.Barrier.huge j
  have pos := Damage.positive j.s
  have far := route.far
  have late : z+50*j.s.high ≤ a := by
    rify at quote size pos far ⊢;linarith only [quote,size,pos,far]
  refine ⟨route.area.later late,?_,?_,?_,?_,voted,route.owner.2.1⟩
  · exact (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 50) zero_le).trans
      (le_add_self.trans late)
  · rify at quote size pos date ⊢;linarith only [quote,size,pos,date]
  · rw [mul_assoc];exact date
  rw [mul_assoc];exact quote

theorem keep (quote : b = a+1200*halfRead j.s) (date : w+1033*halfRead j.s = b)
    (voted : Splice.Voted j e.x a w dye)
    (edges : ∀ f : Scalar.Symbols j.s, Twenty.outside scar f.val →
      ∀ k : Scalar.Bits j.s (Ribbon.receiver305 g).degree,
      Stage.inside j.s (Caller.offset j.s f k) Curtain.radius)
    (ink : Duet.Letters (g:=g) j e.x w (inkAt j e.x w) scar) : Sealed (g:=g) j e scar := by
  have s := route.seed quote date voted
  have letters := s.keepLetters route.owner (Route.now e) (route.short s) edges ink
  have near : b ≤ a+1300*halfRead j.s := by
    rw [quote]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have span : w ≤ a+reachSpan j.s := by
    refine (le_self_add.trans s.date.le).trans (near.trans ?_)
    unfold reachSpan
    rw [mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have bank := s.area.paid le_rfl s.stop s.floor span
  exact from_vote route.owner s.ready near s.stop (paidWatch bank le_rfl voted) letters

end Route

end
end Gacs.Paper.Frontier.Cradle.Glass.Post
