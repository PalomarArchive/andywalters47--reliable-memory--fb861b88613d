module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetPassageLane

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

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Spine

variable {y : ℤ}

namespace Passage
open Seventeen.Locus

namespace Lane
variable (R : Lane (g:=g) j o x a b)
include R

/-- Every current member here is either an uninterrupted old
member or has a last actual grant at this very pitch. Direction
is left free, including at the center. -/
theorem story (_early : beginRim j.s a ≤ t) (done : t ≤ b)
    (on : belonging j.A o x t) :
    (∀ u ∈ Set.Icc (beginRim j.s a) t, belonging j.A o x u) ∨
      ∃ u v dir, Taken j.A x (startRim j.s a) t o u v dir := by
  have law := j.table (Sprout.funds j)
  have col := R.scan done
  by_cases whole : Seventeen.Locus.Column.unbroken j.A x (startRim j.s a) t
  · left
    intro u range
    have h := initial_segment col law whole on
      ((warmRim j.s a).2.trans_le range.1) range.2
    have before := ((warmRim j.s a).1.trans (geared j.s a)).trans_le range.1
    have au := le_self_add.trans before.le
    have seen := R.see u ⟨au,range.2.trans done⟩
    have seen' := R.see t ⟨au.trans range.2,done⟩
    rw [←R.column.high] at before
    by_cases mem : (atCell j.A ⟨x,u⟩).kind = .member
    · exact (h.current R.column law before done seen' seen mem).1
    obtain ⟨hold⟩ := h.history R.column before done seen R.short
    have old := hold.old law mem on.2
    exact (R.older u ⟨au,range.2.trans done⟩ (h.colony R.column law before done seen')
      ⟨h.2.2 _ ⟨le_rfl,range.2⟩,mem,old.trans (Nat.add_le_add_left hold.charges _)⟩).elim
  right
  have lim : t ≤ startRim j.s a + attribSpan j.s :=
    (done.trans R.short).trans (add_le_add le_self_add (le_self_add.trans (inside_full j.s)))
  exact col.broken law j.orders (within_J lim) (by
    have prior := law.budget.cover
    unfold lossJ at prior
    omega) on whole

end Lane

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

