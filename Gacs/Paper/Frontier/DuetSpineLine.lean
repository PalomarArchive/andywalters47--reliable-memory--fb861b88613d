module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetSpineSeen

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

/-- The earlier grant might predate the start of accounting. Charge
only time after the visit at which its descendant was still observed. -/
theorem sameRun
    (early : Heir j.fields (ray j.s y D) o (startRim j.s a) i w n)
    (limit : n ≤ 75) (warm : beginRim j.s a ≤ u) (wu : w ≤ u)
    (done : t ≤ b) (late : Heir j.fields (ray j.s y D) o (startRim j.s a) i t n) :
    family j.fields (ray j.s y D) o (startRim j.s a) i n (u+markTime j.s (n-i)) t := by
  have d := j.protocol (Sprout.funds j)
  induction early generalizing t with
  | @old i w first cell steady =>
    refine (R.tests.priorOrGift d j.clearClock limit (warm.trans le_self_add)
      done late).resolve_right ?_
    rintro ⟨v,_,_,h,_⟩
    have := h.distance.1
    omega
  | @child i n w l z gift choose lost load prev ih =>
    have dim := prev.distance.1
    have cnt : i+1 ≤ 75 := dim.trans limit
    refine (R.tests.priorOrGift d j.clearClock (by omega) (warm.trans le_self_add)
      done late).resolve_right ?_
    rintro ⟨v,vt,pay,act,unmarked⟩
    have cap := vt.le.trans done
    have arc := ih limit (gift.prior.le.trans (gift.latest.trans wu)) cap act
    have reserve := markStep j.s u (n-(i+1))
    rw [show n-(i+1)+1=n-i by omega,add_right_comm _ j.s.high] at reserve
    have date := le_of_add_le_add_right (reserve.trans pay.le)
    have child := Heir.child gift choose lost load prev
    have fire := (R.tests.service j.writes j.clearClock cnt (warm.trans le_self_add)
      cap arc).marked (fun f h => R.seenOutside limit
        (warm.trans (le_self_add.trans h.1)) (wu.trans (le_self_add.trans h.1))
        (h.2.trans cap) child (arc _ h)) date
    exact Bool.false_ne_true (unmarked.symm.trans fire)

end Zone

/-- Any later observation with the same root pays for its whole final interval. -/
theorem sameLine : SameLine := by
  intro g j o y D a b t u i n R limit warm _ done first last
  exact R.sameRun first limit warm le_rfl done last

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

