module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetChainRamp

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

namespace Chain

namespace Ramp
variable (ramp : Ramp (g:=g) j o a b u v i D)
include ramp

/-- A contact in the measured interior has an actual grant
from the held member, with no release before the observation.
The issuer was clear at its read. -/
theorem bill (warm : u+100*j.s.high ≤ c) (room : c+100*j.s.high ≤ v)
    (hit : j.contact (siteAt (g:=g) j o i) D c) :
    let x := siteAt (g:=g) j o i
    let y := near j.A x D
    ∃ p q, u < q ∧ Taken j.A y (startRim j.s a) c o p q (!D) ∧
      (j.fields.repair (j.h x p)).decaying = false ∧
        ∀ z ∈ Set.Icc q c, loadAt j.fields ⟨x,z⟩ < loadAt j.fields ⟨y,z⟩ := by
  intro x y
  have uc := le_self_add.trans warm
  have cv := le_self_add.trans room
  have vb := (ramp.level v ⟨uc.trans cv,le_rfl⟩).2
  have col := ramp.panel.lane _ ramp.cap
  have atC := homePeer ramp.peer ⟨(le_self_add.trans ramp.start).trans uc,cv.trans vb⟩
    (ramp.life c ⟨uc,cv⟩) (ramp.mid ⟨uc,cv⟩) hit
  obtain ⟨t,interval,high,peerRun⟩ :=
    mature col ramp.peer ramp.beginAt warm room vb ramp.life ⟨atC,hit⟩
  have ut := uc.trans interval.1
  have tb := interval.2.trans vb
  obtain ⟨p,q,uq,gift⟩ := onlyGifts ramp.panel ramp.start ut tb
    (ramp.level _ ⟨ut,interval.2⟩).1 ramp.cap ramp.inside
    (fun z h => ramp.life z ⟨h.1,h.2.trans interval.2⟩) ramp.lack high
  have qc : q ≤ c := le_of_not_gt (fun h =>
    installedAfter.absence (D:=!D) (a:=a) ⟨p,q,h,gift⟩ peerRun)
  have donor := donorLife ramp.peer tb gift
  have free := (gift.grant.issued (gift.kept _ ⟨le_rfl,gift.latest⟩).2
    (j.protocol (Sprout.funds j)).heal).2.2.1.2.2.2.2.1
  rw [opposite_pitch] at donor free
  refine ⟨p,q,uq,⟨gift.first,gift.read,qc,gift.early,gift.change,gift.grant,
    fun z h => gift.kept z ⟨h.1,h.2.trans interval.1⟩⟩,free,?_⟩
  intro z h
  have zv := h.2.trans cv
  have fee : Taken j.A y (startRim j.s a) z o p q (!D) :=
    ⟨gift.first,gift.read,h.1,gift.early,gift.change,gift.grant,
      fun w k => gift.kept w ⟨k.1,k.2.trans (h.2.trans interval.1)⟩⟩
  have short : z < q+(Boundary.clearDelay:Time)*j.s.low :=
    (zv.trans ramp.span).trans_lt (add_lt_add uq
      ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans_lt (beforeRelease j.s)))
  have cost := (fee.price (ramp.peer.scan (zv.trans vb))
    (j.protocol (Sprout.funds j)) j.clearClock).resolve_right short.not_ge
  dsimp only [y] at cost
  rw [opposite_pitch] at cost
  have falls := lower col gift.first (gift.prior.le.trans h.1) (zv.trans vb)
    (glue donor (fun w e => ramp.life w ⟨uq.le.trans e.1,e.2.trans zv⟩))
  exact falls.trans_lt (by rw [cost];exact Nat.lt_succ_self _)

end Ramp


end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

