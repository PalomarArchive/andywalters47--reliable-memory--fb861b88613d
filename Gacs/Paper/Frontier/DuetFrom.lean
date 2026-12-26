module

public import Gacs.Paper.Frontier.DuetLaunch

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

variable {s : Six.Schedule (completed e).window} {z : Record e 0} {p : Record e r}

theorem fromZero (first : fitsSix e s 0 z) (next : fitsSix e s r p)
    (y : Fin 3) (site : i < j.s.Q) : ready z i ≤ p.dates i (jobBegin j.s r y) := by
  obtain ⟨_,za,zb,_⟩ := first
  obtain ⟨_,pa,pb,_⟩ := next
  obtain ⟨date,_,low,_⟩ := reading p y site
  have u := (beginAt z site).1
  by_cases h : r = 0
  · subst r
    have A : z.a = p.a := za.trans pa.symm
    have B : z.b = p.b := zb.trans pb.symm
    have lim : jobBegin j.s 0 y ≤ resetAge j.s 0 := by
      have right : jobEnd j.s 0 y ≤ sendAge j.s 0 :=
        (jobDates (Ribbon.receiver305 g) j z.deck.room 0 y).2.1
      unfold jobEnd sendAge Desk.begin at right
      unfold resetAge
      have := (interval j.s 0 z.deck.room).2.2.2
      omega
    have left : WorkBand.threshold j.s 0 ≤ Warp.ready (localVisit j.s 0) := by
      simp only [WorkBand.threshold,Wave.origin,Fin.val_zero,zero_mul,add_zero,Warp.ready,localVisit]
      omega
    have cmp := Serving.ordered z.deck z.complete site left lim
      (Legal.beforeReader j.s 0 y z.deck.room)
    unfold ready
    unfold Record.dates at cmp ⊢
    rw [A,B] at cmp ⊢
    exact cmp
  have wide := gap j.s z.core.size z.deck.room (show (0:Fin 3) < r by omega)
  have step := (s.compute 0).right.ordered (s.compute r).left (by omega)
  rw [zb] at u
  rw [pa] at date
  exact u.2.trans (step.le.trans date.1)

theorem runway (first : fitsSix e s 0 z) : z.a + 2*j.s.high ≤ z.b := by
  rw [first.2.1,first.2.2.1]
  have wide : beginRound j.s 0 + 124000002 < endRound j.s 0 := by
    have part := (interval j.s 0 z.deck.room).2.2.2
    have large := z.core.size
    unfold beginRound endRound Eval.unit
    unfold Eval.unit at part
    omega
  have span := Gate.distant s.above (s.compute 0).left (s.compute 0).right wide
  exact (add_le_add_right (mul_le_mul_of_nonneg_right
    (by norm_num : (2:Time) ≤ 62000000) zero_le) _).trans span.le

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

