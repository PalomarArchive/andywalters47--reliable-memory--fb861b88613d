module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetSpineGive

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

/-- Membership carries the origin through every retained call. -/
theorem stillHere (arc : MemberRun j.A x a b) (here : belonging j.A o x a) :
    belonging j.A o x b := by
  refine ⟨?_,arc.live _ ⟨arc.first,le_rfl⟩⟩
  have h := j.stored (Sprout.funds j) arc arc.first le_rfl
  refine Eq.trans ?_ here.1
  change x - (j.markAt x b).addr.val * (j.s.B:ℤ) = x - (j.markAt x a).addr.val * (j.s.B:ℤ)
  rw [h]

/-- Both the sensor and the held joint use the true adjacent sites. -/
theorem secure (guard : Fourteen.guard j.A.M j.A.h x t true)
    (f : j.contact x D t) (m : Seventeen.member j.A (near j.A x D) t)
    (h : j.contact x (!D) t) (n : Seventeen.member j.A (near j.A x (!D)) t) :
    braced (Seventeen.neighborsAt j.A x t) := by
  intro d
  left
  by_cases eq : d = D
  · subst d
    exact sibling_support j.ground guard f m
  have eq' : d = !D := by cases d <;> cases D <;> simp_all only [Bool.not_true,Bool.not_false]
  subst d
  exact sibling_support j.ground guard h n

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

