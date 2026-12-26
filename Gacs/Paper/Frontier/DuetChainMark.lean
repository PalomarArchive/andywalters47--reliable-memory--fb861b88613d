module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetChainBill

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

theorem service (left : u ≤ w) (right : t ≤ v) (vb : v ≤ b) :
    ServiceArc j.fields (siteAt (g:=g) j o i) w t := by
  have L := ramp.panel.lane _ ramp.cap
  refine ⟨L.column.ground,L.column.high,j.writes,j.clearClock.active,
    fun z h => (ramp.life z ⟨left.trans h.1,h.2.trans right⟩).2,?_⟩
  exact fun z h => L.see _ ⟨(le_self_add.trans ramp.start).trans (left.trans h.1),
    h.2.trans (right.trans vb)⟩

/-- Every sight on this side keeps the marking timer running.
A visible higher load suffices even without exposure. -/
theorem marked (paid : u+3200107*j.s.high ≤ c)
    (space : c+100*j.s.high ≤ v) :
    (j.fields.repair (j.h (siteAt (g:=g) j o i) c)).decaying = true := by
  have cv := le_self_add.trans space
  have vb := (ramp.level v ⟨(le_self_add.trans paid).trans cv,le_rfl⟩).2
  have time : u+100*j.s.high+3200007*j.s.high ≤ c := by
    rw [add_assoc,←add_mul]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans paid
  apply (ramp.service le_self_add cv vb).marked _ time
  intro t h
  have side : t ∈ Set.Icc u v := ⟨le_self_add.trans h.1,h.2.trans cv⟩
  rcases pressure_or_bond j.fields (ramp.life _ side) (ramp.mid side) with ex|⟨met,read⟩
  · exact .inl ex
  obtain ⟨p,q,_,gift,_,rising⟩ := ramp.bill h.1 ((add_le_add_left h.2 _).trans space) met
  refine .inr ⟨D,fun q => ramp.mid side (by
    have h := q.2
    rwa [show ((j.fields.input (Fields.nearby (siteAt (g:=g) j o i) t)).center).toHead =
      (atCell j.A ⟨siteAt (g:=g) j o i,t⟩).toHead from
      congrArg (fun z => z.toCell.toHead) (j.fields.actor _)] at h),?_⟩
  rw [read]
  exact rising t ⟨gift.latest,le_rfl⟩

/-- Any sufficiently late interval of six thousand dwells has
a contact. Otherwise the ordinary marked-exposure rule ends
the life. -/
theorem meeting (paid : u+3200107*j.s.high ≤ w)
    (space : w+6000*j.s.high+100*j.s.high ≤ v) :
    ∃ c ∈ Set.Icc w (w+6000*j.s.high), j.contact (siteAt (g:=g) j o i) D c := by
  have uw := le_self_add.trans paid
  have tv := le_self_add.trans space
  have vb := (ramp.level v ⟨uw.trans (le_self_add.trans tv),le_rfl⟩).2
  by_contra none
  apply (ramp.service uw tv vb).dies _ _ le_rfl
  · exact fun t h => ramp.marked (paid.trans h.1) ((add_le_add_left h.2 _).trans space)
  intro t h
  have side : t ∈ Set.Icc u v := ⟨uw.trans h.1,h.2.trans tv⟩
  exact (pressure_or_bond j.fields (ramp.life _ side) (ramp.mid side)).resolve_right
    (fun h' => none ⟨t,h,h'.1⟩)

end Ramp


end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

