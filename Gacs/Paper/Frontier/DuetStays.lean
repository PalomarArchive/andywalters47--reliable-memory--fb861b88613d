module

public import Gacs.Paper.Frontier.WorkBandAllJobsRetire
public import Gacs.Paper.Frontier.DuetWritten
public import Gacs.Paper.Frontier.DuetCutRest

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

theorem Cut.rest (h : Cut e w z b) (exit : agreed j e.x b) :
    ∃ a, Resting j e.x b (e.u-18*j.s.high) a := by
  have sectionDry : j.clearBand e.x (seedAt j.s w) (e.u-18*j.s.high) :=
    fun x near t l r => h.dry x near t (le_self_add.trans_lt l) r
  refine resting (j:=j) (Assembly.receiver.room g) h.stretch.strip h.paid
    h.stretch.late (j.outer_rim sectionDry) ?_ h.enough exit
  intro t date
  have step : w ≤ b := by
    obtain ⟨_,_,go⟩ := h.active
    exact go.1.1
  obtain ⟨v,_,first,age,cap⟩ :=
    h.link.linked t ⟨step.trans date.1,date.2.trans tsub_le_self⟩
  exact ⟨v,first,age,cap⟩

/-- The actual old decision cannot have retired the colony. An intact
pitch outside the struck cone would still be too old at capture. -/
theorem stays : Stays := by
  intro g j e w z b h cap
  have band := h.stretch
  have agree := trueRetirement (Ribbon.receiver305 g) j band
  intro n on
  by_contra! die
  have doomed : agreed j e.x b := by
    by_contra bad
    exact agree (Doom.divide ⟨n,on,Bool.eq_true_of_not_eq_false die⟩ bad)
  obtain ⟨a,r⟩ := h.rest doomed
  obtain ⟨i,left,right,tail⟩ := h.ofRest r
  have ok := Stage.around.inner tail.inside (k:=i) (by unfold Stage.around;omega)
  have ownI := Nat.lt_of_succ_lt ok.2
  obtain ⟨members,young⟩ := cap.2.1 e.u le_rfl le_self_add
  have fee : byTime j.s (e.u-18*j.s.high) e.u 108 := by
    apply h.ceiling.ge.trans
    apply add_le_add le_rfl
    rw [Nat.cast_ofNat]
    have d := (limits j.s).2.2.2.2
    rify at d ⊢;linarith
  have age := (sealedCone e tail (by unfold Stage.around;omega)
    le_rfl e.u ⟨tail.bound.trans tail.endAt,le_rfl⟩ fee (own members ownI)).1
  change j.s.U-2*j.s.Q < (stateRow j.r j.h e.x e.u i).age.val at age
  change 4*(stateRow j.r j.h e.x e.u (j.s.Q/2)).age.val ≤ 3*j.s.Q at young
  have large := Stage.patch_size (s:=j.s) (room_of_width j.s (Assembly.receiver.room g))
  have room : 4*j.s.Q ≤ j.s.U := le_add_self
  have pitch := pitch_distance (s:=j.s) (n:=600) members.2.1
    (show j.s.Q/2 < j.s.Q by omega) i ownI (by omega) right
  omega

#print axioms stays

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

