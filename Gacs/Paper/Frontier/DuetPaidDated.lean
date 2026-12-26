module

public import Gacs.Paper.Frontier.DuetPaidWarm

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

theorem paidDated :
  ∀ (r : MachineStage g) {o x : ℤ} {a u t : Time},
    funded r.s → PaidRow (g:=g) r o a t →
    Twelve.colony x (atCell r.A ⟨x,t⟩).toHead = o →
    Mature (atCell r.A ⟨x,t⟩) (768*r.s.Q) →
    a+267*r.s.high < u → u+oldLag r.s r.s.Q = t →
    Voted r o a u (atCell r.A ⟨x,t⟩).color := by
  intro r o x a u t funds cover base old past fee
  obtain ⟨i,site,rfl⟩ := Cradle.Splice.writer base
  have start : a+r.s.high < u := lt_of_le_of_lt
    (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 267)) _) past
  have aged := paidWarm (g:=g) funds cover i site old start fee
  have sheets := paidSheet (g:=g) r funds cover base old (by omega) start fee.le
  have surv (k : ℕ) (loc : k < r.s.Q) : Watched r (pitch r o k) o a u := by
    obtain ⟨c,reads⟩ := cover.site (l:=k) (by unfold innerAddr;omega)
    have l : u ≤ t := le_self_add.trans fee.le
    exact ⟨(sheets k loc).1,c.short l,fun v h => reads v ⟨h.1,h.2.trans l⟩,
      l.trans cover.span⟩
  intro k hk
  refine ⟨sheets k hk,?_⟩
  have spread := diffuse (f:=fun q => posAge r (pitch r o q) u) (n:=r.s.Q)
    (fun q h => skew r funds h (surv q (by omega)) (surv _ h) past le_rfl)
    i k site hk
  have size := (stages r.s).1
  have paid := funds.cover
  have reach : 10496*r.s.Q ≤ r.s.U := by
    unfold lossJ budgetJ at paid
    rw [show attribUnits = 846302829 by decide] at paid
    omega
  unfold Rain.base
  omega

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

