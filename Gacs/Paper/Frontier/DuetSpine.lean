module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetSpineMeeting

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

/-- A fresh occupation keeps its parent. For an older occupation use
the first meeting. An earlier root has less depth, so it gives an
already mature contact. An equal root pays for one final meeting. -/
theorem allCharges (h : ℕ) : Paid (g:=g) j o y D a b h := by
  induction h with
  | zero =>
    intro i n t _ _ dim future
    have := future.distance.1
    omega
  | succ h ih =>
    intro i n t cap done dim future v time here
    let w := charge j.s a h
    have warm : beginRim j.s a ≤ w := warmCharge _ _ _
    have span : w+3200500*j.s.high + markTime j.s h + 3200500*j.s.high ≤ v := by
      simpa only [w,add_assoc,charge] using time.1
    have room := (le_self_add.trans (le_self_add.trans span) :
      w+3200500*j.s.high ≤ v)
    have wv := le_self_add.trans room
    have vb := time.2.trans done
    have cnt := future.distance.1.trans cap
    have warded := R.ward ih cap done dim future time.2
    have fund := Sprout.funds j
    have law := j.protocol fund
    have first := (geared j.s a).trans_le warm
    obtain ⟨k,later⟩ := R.tests.classify law j.clearClock j.orders (i:=i) (by omega) (first.trans_le wv) vb here
    have old (kept : ∀ z ∈ Set.Icc w v, belonging j.A o (site j y D i) z) :
        belonging j.A o (site j y D (i+1)) v ∧ j.contact (site j y D i) D v := by
      obtain ⟨c,wc,ce,atC,_⟩ := R.meeting cnt warm room vb kept
      have above := le_self_add.trans wc
      have cv := ce.trans room
      have ct := cv.trans time.2
      obtain ⟨m,earlier⟩ := R.tests.classify law j.clearClock j.orders (i:=i+1) cnt (first.trans_le above)
        (ct.trans done) atC
      have small := earlier.limited
      rw [show healSpan = 43 by decide] at small
      have ord := (earlier.ordered law (R.tests.nonrise j.clearClock)
        future (by omega) ct done).1
      rcases ord.lt_or_eq with strict|rfl
      · exact R.olderCase cnt warm wc cv vb warded kept
          (ih (strict.le.trans cap) (ct.trans done) (by omega) earlier)
      exact R.repeatCase cap warm ⟨above,cv⟩ time.2 done
        ((add_le_add_left (add_le_add ce (markMono j.s (by omega))) _).trans span)
        kept earlier future
    cases later with
    | old _ _ whole =>
      apply old
      exact fun z h => R.tests.oldMember law (by omega) (warm.trans h.1)
        h.2 vb here whole
    | @child _ _ _ r z gift _ _ _ parent =>
      rcases le_total z w with early|late
      · exact old fun q e => gift.kept q ⟨early.trans e.1,e.2⟩
      exact R.giftCase cnt vb warded gift parent.current.2 late

end Zone

/-- The inward-link budget is a function of actual grant depth only. -/
theorem inwardPaid : InwardPaid := by
  intro g j o y D a b t i n R cap done future
  exact R.allCharges (n-i) cap done le_rfl future

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

