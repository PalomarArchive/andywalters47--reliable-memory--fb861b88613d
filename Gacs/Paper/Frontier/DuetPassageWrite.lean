module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetPassageGoal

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

section
variable {s₀ : Level} {m₀ : Ten.Input (Control.S s₀)} {w₀ : Control.D s₀}

/-- A unit signed jump is an existing joint even across the age cut. -/
theorem unitJoined {l r : Cell s₀} {k : Bool} (m : Matched l r D)
    (step : jump k l r = 1) : siblings l r D := by
  have p : represents l (l.age.val:ℤ) := by simp [represents]
  apply Seventeen.adjacent m p (Seventeen.project p r)
  cases k <;> simp only [jump,Seventeen.signed,Seventeen.height,Bool.false_eq_true,
    ite_false,ite_true] at step ⊢ <;> omega

/-- A paid correction reading a missing joint has to validate that
side as the actual clock discrepancy. A dying peer cannot grant it. -/
theorem towardGap (move : moves (Control.pulseRead m₀) m₀.center.2.depth)
    (paid : Control.permitted m₀)
    (gap : ¬siblings (Control.cells m₀).center ((Control.cells m₀).side D) D) :
    (m₀.side D).2.death.dying = false := by
  obtain ⟨dir,way,signal⟩ := paid.1.2.2.2
  have check := (along way).mp move
  have eq : D = dir := by
    by_contra h
    have rev : D = !dir := by cases D <;> cases dir <;> first | rfl | exact (h rfl).elim
    subst D
    exact gap (unitJoined (check.2.2.2.1 _).2 check.2.2.2.2.2.1)
  subst dir
  rcases signal with ⟨_,_,wit⟩|⟨recv,_⟩
  · exact wit.2.2.2.2.2.2.1
  exact (gap recv.1.2).elim

/-- No age write is available on the last call into the armed peer. -/
theorem keepAge (step : Control.Follows m₀ w₀)
    (mem : m₀.center.2.kind = .member) (new : w₀.kind = .member)
    (pin : (Control.cells m₀).center.frozen.val ≠ 0)
    (gap : ¬siblings (Control.cells m₀).center ((Control.cells m₀).side D) D)
    (armed : (m₀.side D).2.death.dying = true) :
    w₀.core.val.age = m₀.center.2.core.val.age := by
  have old : m₀.center.2.kind.live := by rw [mem];trivial
  have live : w₀.kind.live := by rw [new];trivial
  have eq := congrArg Head.age (step.head live.1)
  rcases (step.survivor old live).2 with ⟨_,act⟩|⟨off,clean,_⟩
  · rw [act] at eq
    change w₀.core.val.age = Control.ageOut m₀ at eq
    rw [eq,Control.ageOut,ite_eq_left ⟨mem,pin⟩,Control.rephase]
    split_ifs with move paid
    · exact False.elim (Bool.false_ne_true ((towardGap move paid gap).symm.trans armed))
    all_goals rfl
  exact (pin (off.2.2.2.1.resolve_right fun h => clean (.inl h.2.1))).elim

end

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

