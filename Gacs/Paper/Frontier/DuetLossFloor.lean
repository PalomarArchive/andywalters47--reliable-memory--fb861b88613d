module

public import Gacs.Paper.Frontier.DuetLossGoal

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
open Fifteen Seventeen
namespace Ridge
variable {x X O Y : ℤ} {D : Bool} {p q : Time}

/-- The paid utility carriers occupy the inner portion of the
left half of the actual body even at the lowest scale. -/
theorem offsetRange (s : Level) {r : ℕ} (ok : Scale s.plan r)
    (width : s.plan.h = 129) (f : Scalar.Symbols s) (k : Scalar.Bits s r)
    (cut : Stage.inside s (Caller.offset s f k) Curtain.radius) :
    700 < Caller.offset s f k ∧ (Caller.offset s f k:ℤ)+700 < center s := by
  have left : 700 < Caller.offset s f k :=
    (by decide : 700 < Curtain.radius).trans cut.1
  have a : k.val < 54*s.P := k.isLt.trans_eq (Height.width s ok)
  have b := Nat.mul_le_mul_right (54*s.P) f.isLt
  rw [Nat.succ_mul,Nat.mul_comm f.val] at b
  change 54*s.P*f.val+54*s.P ≤ (Height.checks s + 8)*(54*s.P) at b
  have lim := Recover.packed s ok width
  unfold carrierWidth at lim
  have outer := cut.1
  unfold Curtain.radius Caller.offset Scalar.index at outer
  unfold Caller.offset Scalar.index Twelve.center
  omega

theorem floorLoss : FloorLoss := by
  intro g j o w t mask base f _ k x b _ _ q read _ _ sleep hole
  let p := Assembly.receiver.design g
  have adj : ∀ d, (Ten.neighborhood j.M.L j.M.B (atTime j.h q) x).adjacent d = true := by
    intro d
    exact (p.contact j.n _ _ read.called.1 base d).trans (decide_eq_true (.inl ⟨trivial,.inl sleep⟩))
  obtain ⟨a,eq⟩ := p.applied j.n (p.inputs j.n (atTime j.h q) x) (j.h x b) read.called
    (p.contact j.n _ _ read.called.1)
  change (p.cell j.n (j.h x b)).2.kind = .vac at hole
  rw [eq,Control.put_kind] at hole
  have on : (j.data x q).kind ≠ .vac := by rw [sleep];decide
  obtain ⟨_,_,d,miss,_⟩ := Control.licensed _ on hole
  exact Bool.noConfusion ((adj d).symm.trans miss)

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

