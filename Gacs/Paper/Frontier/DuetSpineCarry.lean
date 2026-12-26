module

public import Exit21.Giver
public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetSpineBrace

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

/-- Interior support required at the dates of real occupations only. -/
def shored (j : MachineStage g) (o y : ℤ) (D : Bool) (i : ℕ) (a b : Time) :=
  ∀ v ∈ Set.Icc a b, belonging j.A o (site j y D i) v →
    belonging j.A o (site j y D (i+1)) v ∧ j.contact (site j y D i) D v

namespace Zone
variable (R : Zone (g:=g) j o y D a b)
include R

/-- Inward protection plus a held outer joint covers both tested
sides of the middle cell. -/
theorem shelter (cnt : i+1 ≤ 120) (sh : shored (g:=g) j o y D (i+1) c t)
    (date : v ∈ Set.Icc c t) (av : a ≤ v) (vb : v ≤ b)
    (here : belonging j.A o (site j y D (i+1)) v)
    (outer : Seventeen.member j.A (site j y D i) v)
    (hit : j.contact (site j y D i) D v) :
    braced (Seventeen.neighborsAt j.A (site j y D (i+1)) v) := by
  have right := sh v date here
  have h := opposite_contact.mpr hit
  rw [R.nextPitch] at h
  apply secure ((R.safe _ cnt).check (.inl rfl) av vb) right.2 _ h
  · rwa [←R.nextPitch,opposite_pitch]
  rw [R.nextPitch]
  exact right.1.2

/-- An actual grant is an anchor even with one pre-installation
death call outstanding. The donor had not armed its death bit. -/
theorem carryGift (cnt : i+1 ≤ 120) (done : t ≤ b)
    (grant : Taken j.A (site j y D i) (startRim j.s a) t o u w D)
    (giver : belonging j.A o (site j y D (i+1)) u)
    (sh : shored (g:=g) j o y D (i+1) w t) :
    MemberRun j.A (site j y D (i+1)) u t := by
  let P := j.protocol (Sprout.funds j)
  let X := site j y D (i+1)
  have au : a ≤ u := le_self_add.trans grant.first.le
  have guarded : ∀ v ∈ Set.Icc u t, Fourteen.guard j.M j.A.h X v true :=
    fun _ h => (R.safe _ cnt).check (.inl rfl) (au.trans h.1) (h.2.trans done)
  have eligible := (grant.grant.issued (grant.kept w ⟨le_rfl,grant.latest⟩).2 P.heal).2.2.1
  rw [R.nextPitch] at eligible
  have off : (j.A.F (j.A.h X u)).dying.self = false := by
    rw [←j.fields.actor]
    exact eligible.2.2.2.2.2.2.1
  have ut := grant.prior.le.trans grant.latest
  refine paid_giver grant.first grant.early ut giver off guarded ?_ ?_
  · exact fun v date => R.young _ cnt v ⟨date.1,date.2.trans done⟩
  intro v time kept
  have uv := grant.prior.le.trans time.1
  have arc := R.run cnt au uv (time.2.le.trans done) kept
  exact R.shelter cnt sh ⟨time.1,time.2.le⟩ (au.trans uv) (time.2.le.trans done)
    (stillHere arc giver) (grant.kept _ ⟨time.1,time.2.le⟩).2
    (R.grantLink cnt done grant ⟨time.1,time.2.le⟩ kept)

end Zone

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

