module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetSpineForce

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

namespace Window
variable (W : Window (g:=g) j o a t)
include W

/-- Price one physical tip independently. Three consecutive upper
dwells in place absorb an opening call before we use inward support. -/
theorem visit (side : sector j.s o y D) :
    ∃ w, a+3320000000*j.s.high ≤ w ∧ w+3*j.s.high ≤ a+6600000000*j.s.high ∧
      ∀ z ∈ Set.Icc w (w+3*j.s.high), belonging j.A o y z := by
  let l := a+3320000000*j.s.high
  let r := l+3250000000*j.s.high
  let e := a+6600000000*j.s.high
  have last : r+3*j.s.high ≤ e := by
    unfold r l e
    rw [add_assoc,←add_mul,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨k,grid,eq⟩ := locatedSite (i:=0) side (by decide)
  simp only [site,ray_zero] at eq
  have funds := Sprout.funds j
  have span : e+4000000000*j.s.high ≤ a+11000000000*j.s.high := by
    unfold e
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have end' : a+11000000000*j.s.high ≤ a+14000000000*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨v,after,stop,mem⟩ := Slices.earlier
    (surveyOfCoverage W.dry W.floor W.spent grid (eq ▸ side : sector j.s o (pitch j o k) D))
    (j.slice_bound funds) (Sprout.stamped W.row grid) (show a ≤ e from le_self_add)
    (span.trans (end'.trans W.room))
  have wall := W.zone side le_rfl (le_self_add.trans after.le)
    (stop.trans (span.trans end')) (stop.trans span)
  rw [←eq] at mem
  have paid := visitFull wall.tests (j.protocol funds) j.writes j.clearClock j.orders
    (3*j.s.high) mem
  have pos := NNReal.coe_pos.mpr (j.M.P.pos.trans_le j.M.P.ordered)
  change 0 < (j.s.high:ℝ) at pos
  have bound : ENNReal.ofReal (3200000000*(j.s.high:ℝ) + 89*((3*j.s.high:Time):ℝ)) <
      volume (Set.Ioc (l:ℝ) (r:ℝ)) := by
    unfold r
    rw [Real.volume_Ioc,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat,add_sub_cancel_left]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
    push_cast
    linarith
  have ext : ¬ Set.Ioc (l:ℝ) (r:ℝ) ⊆ leads (3*j.s.high) (misses j.A o y a v) :=
    fun sub => bound.not_ge ((measure_mono sub).trans paid)
  obtain ⟨q,range,ok⟩ := Set.not_subset.mp ext
  have nq := (NNReal.coe_nonneg _).trans range.1.le
  have qv := Real.coe_toNNReal _ nq
  have lq : l < q.toNNReal := NNReal.coe_lt_coe.mp (by rw [qv];exact range.1)
  have qr : q.toNNReal ≤ r := NNReal.coe_le_coe.mp (by rw [qv];exact range.2)
  have right := (add_le_add_left qr (3*j.s.high)).trans last
  refine ⟨_,lq.le,right,?_⟩
  intro z h
  by_contra miss
  apply ok
  refine ⟨z,⟨⟨NNReal.coe_lt_coe.mpr ((le_self_add.trans_lt lq).trans_le h.1),
    NNReal.coe_le_coe.mpr (h.2.trans (right.trans after.le))⟩,by simpa using miss⟩,?_,?_⟩
  · simpa only [qv] using NNReal.coe_le_coe.mpr h.1
  simpa only [NNReal.coe_add,qv] using NNReal.coe_le_coe.mpr h.2

end Window

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

