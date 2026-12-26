module

public import Ports.Held
public import Ports.Broad
public import Gacs.Paper.Frontier.DuetStartAssembly

/-! CLAUDE_1, 24 December 2026. §§5, 19.5. The first word of a colony at start-up when its home is hit in the first
hundred dwells. The poll of the last mature stock comes after the hit. Its print is kept up to the capture, or an earlier
capture is recorded on a clean band and is linked. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical Control
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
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


namespace Impact
open Seventeen.Locus
variable {O : ℤ} {D : Bool}

/-- **The first word at start-up when the own home is hit.** -/
theorem dawn_hit {q : j.RecoveryWindow} (init : j.startBirth) (birth : j.startNear q.y q.u)
    (cap : captures j.r j.h q.y q.u) (hit : hitAt j.s j.L j.h q.y 0 false y z) (soon : z < 102*j.s.high)
    (dry : j.clearBand q.y (105*j.s.high) q.u) (mask : FirstShield (g:=g) j q.y q.u scar) :
    Any.Prior q ∨ ∃ dye, Letters (g:=g) j q.y q.u dye scar := by
  have early := birth.1
  have pos : 0 < j.s.high := Damage.positive j.s
  have zero (dye : Bool) : Letters (g:=g) j q.y q.u dye (fun _ => 0) → Letters (g:=g) j q.y q.u dye scar :=
    fun ink f away k => ink f (fun l => mask.1 ▸ away 0) k
  obtain ⟨p,i,n,peak⟩ := last init birth cap hit
  obtain ⟨a,w,d,P⟩ := ballot init birth cap hit peak
  have code := printed mask init birth hit peak.date P
  have wq := Curtain.deepQ j
  have wide600 : (102000000000000:Time)*j.s.high ≤ 600*(j.s.Q:Time)*j.s.high :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 102000000000000 ≤ 600*j.s.Q by omega)) zero_le
  have first : z+600*(j.s.Q:Time)*j.s.high ≤ w := P.gap.resolve_left fun h => by
    have := h.trans_lt soon
    rify at this wide600 pos; linarith only [this,wide600,pos,NNReal.coe_nonneg w]
  by_cases short : q.u < w+(j.s.compute:Time)*j.s.low
  · right
    refine ⟨inkAt j q.y w,fun f away k => ?_⟩
    have left := (mask.2 f away k).1
    have site : Caller.offset j.s f k < j.s.Q := by unfold Stage.inside at left;omega
    refine (localHold (P.edition mask peak cap f away k) (P.seed site) ?_ _).trans (code f away k)
    intro v date _ p start read _ mem
    exact postYoung P birth hit first start (read.before.le.trans date.2)
      (read.before.trans (date.2.trans_lt short)) site mem
  push Not at short
  obtain ⟨u,wu,uw,recorded,full⟩ := earlier init birth cap hit peak P first short
  obtain ⟨v,wv,vu,snap⟩ := P.settledRead wu (uw.le.trans short) early recorded full
  have vq : v < q.u := (vu.trans_lt uw).trans_le short
  have dc : 105*j.s.high+1000000000000*j.s.high ≤ v := by
    have := first.trans wv
    rify at this wide600 pos ⊢; linarith only [this,wide600,pos,NNReal.coe_nonneg z]
  have lead : q.u ≤ v+2*j.s.next.high := by
    rify at early ⊢; linarith only [early,NNReal.coe_nonneg v,NNReal.coe_nonneg j.s.next.high]
  exact (Cradle.Glass.Thrust.captured_before init cap snap vq dry dc lead).imp_right fun ⟨D,row⟩ => ⟨D,zero D row⟩


end Impact
end FirstInk
end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk.Impact.dawn_hit
