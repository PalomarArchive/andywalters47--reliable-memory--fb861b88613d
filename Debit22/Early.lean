module

public import Debit22.Next

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Debit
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
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Stage.Doom

open Shoulder (Pick)
open Spine.Passage.Chain


/-- The first launch has a protected pitch wherever letters have to be
supplied. The date hypotheses are exactly the near-strike dates. -/
structure StartPoint (j : MachineStage g) (e : j.New) (c z b : Time) (i : ℕ) : Prop where
  near : b ≤ z+2000000*j.s.high
  close : 16*z ≤ 16*b+halfRead j.s
  blank : ∀ p, b ≤ p → ¬RecentStamp j e.x p e.v
  site : i < j.s.Q
  inside : Stage.inside j.s i 1000000000000000
  safe : j.cleanStrip e.x i 1000000000000000 c e.v

namespace Survey
variable (f : Survey j e c X z x b q n)
include f

theorem firstDate : q+1 ≤ b+1210*halfRead j.s := by
  have endAt := f.chosen.before
  have wide := Blank.room j
  have high := Shoulder.unit j
  have pos := Damage.positive j.s
  rify at pos endAt wide high ⊢
  linarith only [pos,endAt,wide,high]

theorem earlyStock (p : StartPoint j e c z b i)
    (start : q ≤ max b z+3000000000*j.s.high)
    (launch : Launch j e.x (q+1) a) (done : a ≤ e.v) :
    4*Phase.phase j (pitch j e.x i) a+8000000000048 ≤ j.s.Q := by
  obtain ⟨r,date⟩ := f.route.resetDate
  have pos := Damage.positive j.s
  have one := Shoulder.unit j
  have early : max b z ≤ z+2000000*j.s.high := max_le p.near le_self_add
  have paid : 16*max b z ≤ 16*b+halfRead j.s := by
    rcases max_choice b z with h|h
    · rw [h];exact le_self_add
    rw [h];exact p.close
  have big : 160000000000000000*j.s.high ≤ halfRead j.s :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast stockWidth j) zero_le
  have hi := launch.stop
  have time : a ≤ b+1300*halfRead j.s := by
    have limit := f.firstDate
    rify at pos hi limit big ⊢
    linarith only [pos,hi,limit,big]
  have short : a ≤ z+100000000000000*j.s.high := by
    rify at pos start early hi one ⊢
    linarith only [pos,start,early,hi,one]
  have past : r ≤ a :=
    (le_self_add.trans date.le).trans ((le_max_left _ _).trans (le_self_add.trans
      (f.chosen.after.trans (le_self_add.trans (le_self_add.trans launch.start)))))
  have angle : 8*a ≤ 8*r+halfRead j.s := by
    rify at pos hi big one paid start date ⊢
    linarith only [pos,hi,big,one,paid,start,date]
  have low := f.route.low date done (Shoulder.beforeCompute j date time)
    short p.inside p.safe p.site past angle
    (Sprout.stamped (launch.first a ⟨le_rfl,le_self_add⟩) p.site)
  have edge : Phase.phase j (pitch j e.x i) a ≤ posAge j (pitch j e.x i) a := min_le_left _ _
  omega

/-- The opening launch uses either the protected pitch or the actual
old stock pitch. Later launches use the pitch of the last retirement. -/
theorem angle (p : StartPoint j e c z b i)
    (from₀ : w = q+1 ∨ ∃ k u v, q+1 ≤ u ∧ w = u+2*j.s.high ∧ Restart j e.x k u v)
    (launch : Launch j e.x w a) (done : a ≤ e.v) :
    ∃ k < j.s.Q, 4*Phase.phase j (pitch j e.x k) a+8000000000048 ≤ j.s.Q := by
  rcases from₀ with rfl|⟨k,u,v,after,rfl,prev⟩
  · rcases le_or_gt q (max b z+3000000000*j.s.high) with start|late
    · exact ⟨i,p.site,f.earlyStock p start launch done⟩
    exact ⟨n,f.chosen.site,f.lateStock late launch done⟩
  exact ⟨k,prev.loss.site,f.next prev after launch done⟩

end Survey
end
end Gacs.Paper.Frontier.Cradle.Glass.Debit
