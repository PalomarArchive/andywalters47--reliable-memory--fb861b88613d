module

public import Reach22.Pin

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
open Spine.Passage

theorem glimpse (tests : RimTests j.A o x dir a b)
    (L : Lane (g:=g) j o x a b) (R : Lane (g:=g) j o (near j.A x D) a b)
    (space : a+4000000000*j.s.high ≤ b) (final : belonging j.A o x b)
    (inner : ∀ z ∈ Set.Icc a b, belonging j.A o x z →
       ¬endCell D (atCell j.A ⟨x,z⟩).toHead) :
    ∃ c, a+200000000*j.s.high ≤ c ∧ c ≤ a+4000000000*j.s.high ∧
      joining (g:=g) j o x D c := by
  let l := a+200000000*j.s.high
  let r := l+3500000000*j.s.high
  let e := a+4000000000*j.s.high
  have last : r+3200500*j.s.high ≤ e := by
    unfold r l e
    rw [add_assoc,←add_mul,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have paid := visitFull tests (j.protocol (Sprout.funds j)) j.writes j.clearClock j.orders
    (3200500*j.s.high) final
  have pos := NNReal.coe_pos.mpr (j.M.P.pos.trans_le j.M.P.ordered)
  change 0 < (j.s.high:ℝ) at pos
  have bound : ENNReal.ofReal (3200000000*(j.s.high:ℝ) + 89*((3200500*j.s.high:Time):ℝ)) <
      volume (Set.Ioc (l:ℝ) (r:ℝ)) := by
    unfold r
    rw [Real.volume_Ioc,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat,add_sub_cancel_left]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
    push_cast
    linarith
  have ext : ¬ Set.Ioc (l:ℝ) (r:ℝ) ⊆ leads (3200500*j.s.high) (misses j.A o x a b) :=
    fun sub => bound.not_ge ((measure_mono sub).trans paid)
  obtain ⟨q,range,ok⟩ := Set.not_subset.mp ext
  have nq := (NNReal.coe_nonneg _).trans range.1.le
  have qv := Real.coe_toNNReal _ nq
  have lq : l < q.toNNReal := NNReal.coe_lt_coe.mp (by rw [qv];exact range.1)
  have qr : q.toNNReal ≤ r := NNReal.coe_le_coe.mp (by rw [qv];exact range.2)
  have right := (add_le_add_left qr (3200500*j.s.high)).trans last
  have seen : ∀ z ∈ Set.Icc q.toNNReal (q.toNNReal+3200500*j.s.high), belonging j.A o x z := by
    intro z h
    by_contra miss
    apply ok
    refine ⟨z,⟨⟨NNReal.coe_lt_coe.mpr ((le_self_add.trans_lt lq).trans_le h.1),
      NNReal.coe_le_coe.mpr (h.2.trans (right.trans space))⟩,by simpa using miss⟩,?_,?_⟩
    · simpa only [qv] using NNReal.coe_le_coe.mpr h.1
    simpa only [NNReal.coe_add,qv] using NNReal.coe_le_coe.mpr h.2
  have early : a ≤ q.toNNReal := le_self_add.trans lq.le
  obtain ⟨c,f,g₁,m⟩ := meet L R early le_rfl (right.trans space)
    (fun t h => inner t ⟨early.trans h.1,h.2.trans (right.trans space)⟩ (seen t h)) seen
  exact ⟨c,lq.le.trans (le_self_add.trans f),g₁.trans right,m⟩

end Spine
end FirstInk
end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
