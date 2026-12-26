module

public import Gacs.Paper.Frontier.RainGlassPeer

/-! An installed nonmember call reads the intended folded address even if the physical arm address is negative or displaced. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}

open Splice

theorem header : HeaderGoal := by
  intro g K a δ j o b i u v q t row site lo hi act age y
  let x := pitch j o i
  obtain ⟨m,base,_⟩ := row.live q ⟨lo,act.before.le.trans hi⟩ i site
  have live := (row.live t ⟨lo.trans act.before.le,hi⟩ i site).1.live
  have funds : 400000000 ≤ j.s.plan.R := Stage.Pending.room_of_width j.s a.margins.smallGap
  have cost := (Rain.cost.1 j.s funds).2.1
  obtain ⟨_,_,_,_,mid,last⟩ := stages j.s
  have high₀ : posAge j (pitch j o i) q < Rain.base j.s + 8000*j.s.Q := by
    unfold tickAt Rain.clock at age
    omega
  have high := high₀.trans_le cost
  have lift := clipped a j act m.live live (high.trans (mid.trans last)).ne
  obtain ⟨head,color,before,applied⟩ := lift
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have idx : Twelve.index (atCell j.A ⟨x,q⟩).toHead = i := by
    apply mul_right_cancel₀ pos.ne'
    change o + (i:ℤ)*j.s.B - Twelve.index (atCell j.A ⟨x,q⟩).toHead*j.s.B = o at base
    omega
  refine ⟨?_,?_,?_,?_,congrArg Memory.narrow before,color.trans ((printTone_nonmember (d:=j.data x q) m.live m.former).trans (studioTone row site ⟨lo,act.before.le.trans hi⟩)),applied⟩
  · rw [show y.center.head = _ from head]; exact decide_eq_false m.former
  · rw [show y.center.head = _ from head]; exact decide_eq_true m.live
  · rw [show y.center.head = _ from head]
    exact Int.ofNat_inj.mp ((HomeBand.addresses.1 j.s (j.data x q).core.val.addr).trans idx)
  · rw [show y.center.head = _ from head];rfl

end
end Gacs.Paper.Frontier.Cradle.Glass

