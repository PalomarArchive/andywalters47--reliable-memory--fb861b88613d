module

public import Gacs.Paper.Frontier.DuetRest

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

/-- A whole protected cone strictly to one side of the middle pitch. -/
theorem spare (e : j.Task) :
    ∃ i : ℕ, j.s.Q/2 + 200 ≤ i ∧ i ≤ j.s.Q/2 + 600 ∧ Stage.inside j.s i 110 ∧
      ∀ k, Stage.around i 110 k → Fourteen.guard j.M j.h (Nineteen.place j.s e.x k) e.u true := by
  have huge := Stage.patch_size (s:=j.s) (room_of_width j.s (Assembly.receiver.room g))
  obtain ⟨z,all⟩ := Curtain.cover (completed e).window
  let i := if z ≤ j.s.Q/2+310 then j.s.Q/2+600 else j.s.Q/2+200
  have mid : Stage.inside j.s i 110 := by unfold Stage.inside i;split <;> omega
  refine ⟨i,by unfold i;split <;> omega,by unfold i;split <;> omega,mid,?_⟩
  intro k near
  by_contra bad
  obtain ⟨l,h⟩ := all k ⟨(Stage.around.inner mid near).2.trans' (Nat.lt_succ_self k),
    e.u,⟨le_rfl,e.event.2.2.1.1.le⟩,bad⟩
  unfold Stage.around i at near
  split at near <;> omega


theorem Cut.ceiling (h : Cut e w z b) :
    e.u-18*j.s.high+18*j.s.high = e.u :=
  tsub_add_cancel_of_le (le_add_self.trans h.stop)

theorem Cut.enough (h : Cut e w z b) : b ≤ e.u-18*j.s.high :=
  le_tsub_of_add_le_right h.stop

theorem Cut.paid (h : Cut e w z b) : seedAt j.s w+2817*j.s.high < b := by
  obtain ⟨_,_,act⟩ := h.active
  exact Doom.lateEnough (j:=j) act.2.1

theorem Cut.budget (h : Cut e w z b) (last : e.u-18*j.s.high ≤ Doom.expiry j.s a) :
    byTime j.s a e.u (36*j.s.Q) := by
  have charge := last.trans (Doom.priced j.s a)
  have rate : 18*j.s.high ≤ 108*(j.s.low/4) := by
    have d := (limits j.s).2.2.2.2
    rify at d ⊢;linarith
  rw [←h.ceiling]
  apply (add_le_add charge rate).trans
  rw [add_assoc,←add_mul]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ zero_le
  exact_mod_cast (show 24*j.s.Q + 108 ≤ 36*j.s.Q by have := (stages j.s).1;omega)

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

