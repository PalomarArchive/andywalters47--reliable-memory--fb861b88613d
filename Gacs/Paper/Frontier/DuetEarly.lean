module

public import Gacs.Paper.Frontier.DuetArrivalGoal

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

section
variable {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow}
    {i : ℕ} {t a b : Time}
private theorem fromOpening (z : Ascent e i t) (room : 400000000 ≤ j.s.plan.R)
    {n : ℕ} (early : e.u ≤ a) (y : Gate e i t n b) (_order : a < b)
    (cap : captures j.r j.h e.y e.u)
    (dry : ∀ w, e.impact w → b+3*j.s.high < w) :
    j.RimStrip e.y a b i := by
  have late := y.hi.le.trans z.date.2
  have none (w : Time) (low : a < w+4*j.s.high) (high : w ≤ b+3*j.s.high)
      (hit : smudge j.s j.L j.h e.y e.a w) : False :=
    (dry w (e.recent_hit cap (early.trans le_self_add) low hit)).not_ge high
  have full (u : Time) (d : u ∈ Set.Icc a b) : members j.r j.h e.y u := by
    by_contra bad
    obtain ⟨w,h,upper,lower⟩ := (z.measured u
      ⟨early.trans d.1,d.2.trans y.hi.le⟩).2.2 bad
    exact (dry w h).not_ge (upper.trans (add_le_add_left d.2 _))
  have data := e.watch_clear (a:=a) (b:=b) (early.trans le_self_add) late none
  have rim : j.rimClear e.y a b := by
    rintro y ⟨k,on,near⟩ v lo hi
    apply Fourteen.cover
    rintro w low high ⟨z,side,bad⟩
    change v < w+4*j.s.high at low
    change w ≤ v+3*j.s.high at high
    have edge : 25*|y-Nineteen.place j.s e.y k| ≤ (j.s.next.B:ℤ) := by
      rw [(limits j.s).1,Nat.cast_mul]
      have size : (25:ℤ) ≤ j.s.Q := by have := (stages j.s).1;omega
      exact mul_le_mul (by omega) near (abs_nonneg _) (by omega)
    have close : |z-y| ≤ 5*(j.s.B:ℤ) := by
      rw [Ten.in_I] at side
      simp only [ite_true,show j.M.B = j.s.B from rfl] at side
      rw [abs_eq_max_neg]
      omega
    have lower := (le_self_add.trans lo.le).trans_lt low
    have upper := high.trans (add_le_add_left hi _)
    exact none w lower upper ⟨z,test_band on edge close,⟨e.early w
      ((early.trans_lt lower).trans_le (by gcongr;norm_num)),
      upper.trans ((add_le_add_left late _).trans e.stop)⟩,bad⟩
  exact ⟨Gap15.affordable room,z.core.inner,rim,data,fun u d _ => full u d,
      fun u d => (z.young u ⟨early.trans d.1,d.2.trans y.hi⟩).below⟩

end

/-- Recovery's cost estimate forces every earlier row to be full
when the first hit is after the pass. -/
theorem earlyStrip : EarlyGoal := by
  intro g j e s z first init later
  have hi : s.ca 0 < s.cb 0 := (s.compute 0).order
  refine ⟨?_,?_⟩
  · rw [first.2.2.1]
    refine fromOpening s.above z.deck.room le_rfl (s.compute 0).right
      ((s.compute 0).left.lo.trans hi) ?_ later
    exact Post.firstCut (Ribbon.receiver305 g) j e (Assembly.receiver.room g) init
  exact (add_le_add z.within.1 (show j.s.high ≤ 2*j.s.high by
    rw [two_mul];exact le_self_add)).trans (runway first)

#print axioms earlyStrip

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

