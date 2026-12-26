module

public import Gacs.Paper.Gap15.ClockRoute

/-! G · §16.4 → §20.2. Every unresolved wait ends at a decoded location. Short intervals have an unconditional, direct payment. The only residual query is long and actually fails one of the two physical checks. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)

/-- Choose the latest decoder date, before the external
wait argument supplies any information. -/
def stamp := Classical.choose e.latest_member

theorem stamp_is_last : Nineteen.last j.r j.h e.y e.stamp e.v :=
  (Classical.choose_spec e.latest_member).1

theorem last_seat (i : Fin j.s.Q) :
    resident j.r j.h e.y (e.seat i.val e.stamp) ∧
    (headAt j.r j.h (e.seat i.val e.stamp)).addr.val = (i.val:ℤ) :=
  (Classical.choose_spec e.latest_member).2 i.val i.isLt

def paidHorizon := e.u + (↑(j.s.plan.R*j.s.Q / 2:ℕ):Time)*j.s.high

theorem short_payment (h : e.v ≤ e.paidHorizon) :
    Nonempty (Slow j.r j.h e.u e.v) := by
  let i : Fin j.s.Q := ⟨0,by have := (stages j.s).1;omega⟩
  have g := e.stamp_is_last
  have cost : 2 * (j.s.plan.R*j.s.Q / 2) ≤ j.s.plan.R*j.s.Q := by omega
  exact e.of_timed (k:=0) g i.isLt (e.last_seat i).2
    ⟨_,le_rfl,.base _ _ _ (g.1.trans h)⟩ (.inl rfl) cost

def outstanding :=
  e.paidHorizon < e.v ∧ ∃ t, Nineteen.last j.r j.h e.y t e.v ∧ (¬e.settled t ∨ ¬e.compares t)

theorem resolved (paid : j.protectedBand e.y e.a e.u e.v) (h : ¬e.outstanding) :
    Nonempty (Slow j.r j.h e.u e.v) := by
  by_cases short : e.v ≤ e.paidHorizon
  · exact e.short_payment short
  apply e.physical_wait paid
  · exact fun t last => by_contradiction fun fail => h ⟨lt_of_not_ge short,t,last,.inl fail⟩
  exact fun t last => by_contradiction fun fail => h ⟨lt_of_not_ge short,t,last,.inr fail⟩

end Stage.Pending

end
end Gacs.Paper.Frontier
