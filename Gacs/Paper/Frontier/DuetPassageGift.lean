module

public import Exit21.Giver
public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetPassagePrevent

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
/-- The registered grant supplies precisely the physical receipt and both histories
needed to retain its contact up to any time the parent is still alive. -/
theorem grantLink (L : Lane (g:=g) j o x a b) (R : Lane (g:=g) j o (near j.A x D) a b) (done : t ≤ b)
    (grant : Taken j.A x (startRim j.s a) t o u w D)
    (time : v ∈ Set.Icc w t)
    (parent : ∀ z ∈ Set.Icc u v, member j.A (near j.A x D) z) :
    j.contact x D v := by
  have au : a ≤ u := le_self_add.trans grant.first.le
  have here := (grant.kept w ⟨le_rfl,grant.latest⟩).2
  have old := (grant.grant.issued here (j.protocol (Sprout.funds j)).heal).1
  have recd : received j.A x u w D := by
    refine ⟨⟨grant.prior,grant.change,here,?_⟩,u,grant.prior,grant.early,grant.grant⟩
    intro z lo hi
    unfold Seventeen.member
    rw [grant.grant.2.2.2 z ⟨lo,hi⟩,old]
    decide
  have vb := time.2.trans done
  refine giftHeld (L.covered.narrow au vb) (R.covered.narrow au vb) recd
    (L.run (au.trans grant.prior.le) time.1 vb
      (fun z h => (grant.kept z ⟨h.1,h.2.trans time.2⟩).2)) ?_
  exact R.run (au.trans grant.prior.le) time.1 vb
    (fun z h => parent z ⟨grant.prior.le.trans h.1,h.2⟩)

/-- An actual grant is an anchor even with one pre-installation
death call outstanding. The donor had not armed its death bit. -/
theorem carryGift (L : Lane (g:=g) j o x a b) (R : Lane (g:=g) j o (near j.A x D) a b) (done : t ≤ b)
    (grant : Taken j.A x (startRim j.s a) t o u w D)
    (giver : belonging j.A o (near j.A x D) u)
    (sh : stands (g:=g) j o (near j.A x D) D w t) :
    MemberRun j.A (near j.A x D) u t := by
  let P := j.protocol (Sprout.funds j)
  let X := near j.A x D
  have au : a ≤ u := le_self_add.trans grant.first.le
  have guarded : ∀ v ∈ Set.Icc u t, Fourteen.guard j.M j.A.h X v true :=
    fun _ h => R.covered.check (.inl rfl) (au.trans h.1) (h.2.trans done)
  have eligible := (grant.grant.issued (grant.kept w ⟨le_rfl,grant.latest⟩).2 P.heal).2.2.1
  have off : (j.A.F (j.A.h X u)).dying.self = false := by
    rw [←j.fields.actor]
    exact eligible.2.2.2.2.2.2.1
  have ut := grant.prior.le.trans grant.latest
  refine paid_giver grant.first grant.early ut giver off guarded ?_ ?_
  · exact fun v date => R.young v ⟨date.1,date.2.trans done⟩
  intro v time kept
  have uv := grant.prior.le.trans time.1
  have arc := R.run au uv (time.2.le.trans done) kept
  exact protectedAt R (au.trans grant.prior.le) done sh ⟨time.1,time.2.le⟩
    (stillHere arc giver) (grant.kept _ ⟨time.1,time.2.le⟩).2
    (grantLink L R done grant ⟨time.1,time.2.le⟩ kept)


end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

