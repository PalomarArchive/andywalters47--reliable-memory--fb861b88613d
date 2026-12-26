module

public import Gacs.Paper.Frontier.DuetProtectedEnd
public import Gacs.Paper.Frontier.DuetStays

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

/-- Any longer protected prefix forces a further actual capture
strictly between the two that were linked. -/
theorem Cut.clipped (h : Cut e w z b) (hold : j.undoomed e.x b) :
    Caller.Clip j e.x (seedAt j.s w) b (e.u-18*j.s.high) (j.s.Q/2) ∧
      e.u-18*j.s.high ≤ splitEnd j.s b := by
  obtain ⟨p,eq,go⟩ := h.active
  have room := Assembly.receiver.room g
  have small := room_of_width j.s room
  have body := p.body (Gap15.affordable small) go.1.2
  have dry := h.dry
  have cap := h.link.prev
  have gap := h.link.gap
  have bt := h.enough
  rw [← eq] at dry cap gap hold ⊢
  have first := (p.from_capture small cap h.cost (go.1.1.trans bt)).2.2.2.1
  have safe := j.pitch_dry dry (show leadIn j.s w + j.s.high ≤ seedAt j.s w from le_rfl)
    ((le_self_add.trans go.1.2.2.1).trans bt) first
  have dry' : j.clearBand p.y (seedAt j.s w) (e.u-18*j.s.high) :=
    fun y q t l r => dry y q t (le_self_add.trans_lt l) r
  suffices span : e.u-18*j.s.high ≤ splitEnd j.s b from
    ⟨⟨room,body.localize,go.2.1,go.2.2,hold,bt,.inl span,j.outer_rim dry',safe⟩,span⟩
  by_contra! short
  have band : j.clearBand p.y (seedAt j.s w) (splitEnd j.s b) :=
    fun y q t l r => dry' y q t l (r.trans (add_le_add_left short.le _))
  obtain ⟨l,t,near,lt,bound,_,_,fresh⟩ := body.physical_capture room go.2.1 band go.2.2 hold
  have after : w < l := lt_of_add_lt_add_right ((go.delay h.cost).trans_lt near)
  exact gap t (after.trans lt) ((bound.trans_lt short).trans_le tsub_le_self) fresh

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

