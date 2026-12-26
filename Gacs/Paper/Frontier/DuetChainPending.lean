module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetChainLife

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

/-- If an edge already counted at v is followed by an outstanding
death call, the dying endpoint already saw the contact. The old
case uses the armed read theorem. A new parent had to be unarmed
when it offered. A new child cannot have a pre-installation read. -/
theorem firm.pending (e : firm (g:=g) j o x D a v)
    (L : Lane (g:=g) j o x a b) (R : Lane (g:=g) j o (near j.A x D) a b)
    (vb : v ≤ b) (vt : v < t) (step : PhysicalRead j.A x u t)
    (due : j.dieLeft x u = 1) (uv : u < v) : joining (g:=g) j o x D u := by
  have short := vt.trans step.short
  have held : ∀ z ∈ Set.Icc u v, j.h x z = j.h x u :=
    fun _ h => step.held _ h.1 (h.2.trans_lt vt)
  rcases e with ⟨hit,w,aw,late,l,r⟩|⟨p,q,gift,parent⟩|⟨p,q,gift,parent⟩
  · have margin : w+50*j.s.high+j.s.high ≤ v := by
      rw [add_assoc,←add_one_mul]
      exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans late
    have wu : w+50*j.s.high ≤ u := le_of_add_le_add_right (margin.trans short.le)
    have wv := le_self_add.trans late
    refine ⟨r _ ⟨le_self_add.trans wu,uv.le⟩,opposite_contact.mp ?_⟩
    refine lastRead (R.run aw wv vb (fun _ h => (r _ h).2)) ?_ wu uv short.le ?_ ?_
      (opposite_contact.mpr hit)
    · rw [opposite_pitch]
      exact L.run aw wv vb (fun _ h => (l _ h).2)
    · rwa [opposite_pitch]
    rwa [opposite_pitch]
  · have qu := le_of_not_gt (fun h => step.stable q h (gift.latest.trans_lt vt) gift.change)
    exact ⟨parent _ ⟨gift.prior.le.trans qu,uv.le⟩,grantLink L R vb gift ⟨qu,uv.le⟩
      (fun _ h => (parent _ ⟨h.1,h.2.trans uv.le⟩).2)⟩
  rw [opposite_pitch] at parent
  have qu : q ≤ u := by
    by_contra! early
    have armed := armedAt (L.run (le_self_add.trans gift.first.le) (gift.prior.le.trans gift.latest)
      vb (fun _ h => (parent _ h).2)) le_rfl (gift.prior.le.trans gift.latest) uv.le
      (early.trans gift.early).le due held
    have give := (gift.grant.issued (gift.kept _ ⟨le_rfl,gift.latest⟩).2
      (j.protocol (Sprout.funds j)).heal).2.2.1
    have inactive : (j.A.F (j.A.h (near j.A (near j.A x D) (!D)) p)).dying.self = false := by
      rw [←j.fields.actor]
      exact give.2.2.2.2.2.2.1
    rw [opposite_pitch] at inactive
    exact Bool.false_ne_true (inactive.symm.trans armed)
  refine ⟨gift.kept _ ⟨qu,uv.le⟩,opposite_contact.mp
    (grantLink R (by rwa [opposite_pitch]) vb gift ⟨qu,uv.le⟩ ?_)⟩
  rw [opposite_pitch]
  exact fun _ h => (parent _ ⟨h.1,h.2.trans uv.le⟩).2

end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

