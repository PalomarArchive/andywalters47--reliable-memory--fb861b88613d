module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetSpineHeld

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
namespace Zone
variable (R : Zone (g:=g) j o y D a b)
include R

/-- All living dates along a registered piece are also guarded. -/
theorem run (cap : i ≤ 120) (start : a ≤ u) (length : u ≤ t) (done : t ≤ b)
    (alive : ∀ v ∈ Set.Icc u t, member j.A (site j y D i) v) :
    MemberRun j.A (site j y D i) u t :=
  ⟨j.ground,length,alive,fun _ h => (R.safe i cap).check (.inl rfl)
    (start.trans h.1) (h.2.trans done)⟩

theorem nextPitch (i : ℕ) : near j.A (site j y D i) D = site j y D (i+1) := R.tests.back

/-- The registered grant supplies precisely the physical receipt and both histories
needed to retain its contact up to any time the parent is still alive. -/
theorem grantLink (cap : i+1 ≤ 120) (done : t ≤ b)
    (grant : Taken j.A (site j y D i) (startRim j.s a) t o u w D)
    (time : v ∈ Set.Icc w t)
    (parent : ∀ z ∈ Set.Icc u v, member j.A (site j y D (i+1)) z) :
    j.contact (site j y D i) D v := by
  have au : a ≤ u := le_self_add.trans grant.first.le
  have here := (grant.kept w ⟨le_rfl,grant.latest⟩).2
  have old := (grant.grant.issued here (j.protocol (Sprout.funds j)).heal).1
  have recd : received j.A (site j y D i) u w D := by
    refine ⟨⟨grant.prior,grant.change,here,?_⟩,u,grant.prior,grant.early,grant.grant⟩
    intro z lo hi
    unfold Seventeen.member
    rw [grant.grant.2.2.2 z ⟨lo,hi⟩,old]
    decide
  have vb := time.2.trans done
  refine giftHeld ((R.safe i (by omega)).narrow au vb) ?_ recd
    (R.run (by omega) (au.trans grant.prior.le) time.1 vb
      (fun z h => (grant.kept z ⟨h.1,h.2.trans time.2⟩).2)) ?_
  · rw [R.nextPitch]
    exact (R.safe _ cap).narrow au vb
  rw [R.nextPitch]
  exact R.run cap (au.trans grant.prior.le) time.1 vb
    (fun z h => parent z ⟨grant.prior.le.trans h.1,h.2⟩)

end Zone

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

