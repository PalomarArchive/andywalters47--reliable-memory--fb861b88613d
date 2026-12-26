module

public import Gacs.Paper.S17.ScarOutward
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. Protect all pitches with an uninterrupted line outward to the end of the body. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace RecoveryWindow
variable (e : j.RecoveryWindow)

/-- Tested pitches with no scar farther out. A central pitch
has to be clear toward both tips. -/
def wing (k : ℕ) := k < j.s.Q ∧
    ((k:ℤ) ≤ center j.s → ∀ l ≤ k, ¬e.scar l) ∧
    (center j.s ≤ (k:ℤ) → ∀ l < j.s.Q, k ≤ l → ¬e.scar l)

variable {e}

theorem wing.sound (g : e.wing k) : ¬e.scar k := by
  rcases le_total (k:ℤ) (center j.s) with w|w
  · exact g.2.1 w _ le_rfl
  exact g.2.2 w _ g.1 le_rfl

/-- Every outward matched port is itself a genuine pitch in this
same clear wing. A matched outward port beyond an end is impossible. -/
theorem wing.next {c y : Cell j.s} {r : Bool} (g : e.wing k)
    (coord : c.addr.val = k) (fit : Matched c y r) (further : Thirteen.ahead c y) :
    ∃ l, e.wing l ∧ near j.A (Nineteen.place j.s e.y k) r =
      Nineteen.place j.s e.y l := by
  have l := fit.that.2
  have step := fit.next
  rw [Thirteen.ahead,centerDist,centerDist,coord,abs_eq_max_neg,abs_eq_max_neg] at further
  rw [coord] at step
  cases r
  · simp only [sign,Bool.false_eq_true,ite_false] at step
    cases k with
    | zero => omega
    | succ k =>
      have lim := g.1
      refine ⟨k,⟨by omega,?_,?_⟩,(j.pitch_next _ k).2⟩
      · exact fun _ n h => g.2.1 (by omega) n (by omega)
      intro z
      omega
  simp only [sign,ite_true] at step
  refine ⟨k+1,⟨by omega,?_,?_⟩,(j.pitch_next _ k).1⟩
  · intro z
    omega
  exact fun _ n h u => g.2.2 (by omega) n h (by omega)

/-- Before any departure or terminal visit, the old active
tests apply and every exterior support still physically exists. -/
def durable (k : ℕ) (t : Time) :=
   member j.A (Nineteen.place j.s e.y k) t ∧
      (stateRow j.r j.h e.y t k).age.on < j.s.U-1

namespace Urgent
variable (q : e.Urgent i v a b)
include q

theorem start_row (on : k < j.s.Q) (h : t ∈ Set.Icc a b) : e.durable k t := by
  have room := q.initial_age h on
  have := q.core.size
  exact ⟨((q.land.base t h).1.2.2 k on).2,by omega⟩

/-- Carry a genuine member life on a chosen wing until the last
observed date, independently of the opposite wing. -/
theorem wing_life (g : e.wing k) (h : t ∈ Set.Icc a e.v)
    (seen : ∀ u ∈ Set.Icc a t, e.durable k u) :
    MemberRun j.A (Nineteen.place j.s e.y k) a t :=
  ⟨j.ground,h.1,fun _ d => (seen _ d).1,fun _ d =>
    q.tested g.1 g.sound d.1 (d.2.trans h.2)⟩
end Urgent
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
