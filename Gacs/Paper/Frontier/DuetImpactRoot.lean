module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactBank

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


namespace Impact
open Seventeen.Locus
variable {O : ℤ} {D : Bool}

theorem shortSpan (j : MachineStage g) :
    11000000000*j.s.high ≤ reachSpan j.s := by
  unfold reachSpan
  apply mul_le_mul_of_nonneg_right _ zero_le
  have size : (44100:Time) ≤ j.s.Q := by exact_mod_cast reach_modulus j.s
  rify at size ⊢;linarith only [size]

/-- Use the actual history only on possible donor positions.
The 43-load bound prevents the backward walk from leaving
the protected strip before the delayed release. -/
theorem Safe.shortRoot (zone : Safe (g:=g) j o t i)
    (floor : 2*j.s.high ≤ a) (start : a ≤ b) (stop : b ≤ t)
    (short : b ≤ a+11000000000*j.s.high) (mem : belonging j.A o (pitch j o i) b) :
    ∃ m, Stage.around i 43 m ∧ ∃ v ∈ Set.Icc a b, belonging j.A o (pitch j o m) v ∧
      Seventeen.Locus.Column.unbroken j.A (pitch j o m) a v := by
  let P : Set ℤ := {x | ∃ m, Stage.around i 43 m ∧ x = pitch j o m}
  have scan : ∀ x ∈ P, Seventeen.Locus.Column j.A x a b := by
    rintro _ ⟨m,near,rfl⟩
    exact (zone.band (n:=m) (by unfold Stage.around at near ⊢;omega) floor stop).1
  have elapsed := short.trans (add_le_add_right (shortSpan j) _)
  have lag := elapsed.trans (add_le_add_right
    (le_self_add.trans (inside_full j.s) : reachSpan j.s ≤ attribSpan j.s) _)
  have law := j.protocol (Sprout.funds j)
  have slack := law.table.budget.safeAge
    (show budgetJ j.s ≤ splitYears + 2*lossJ j.s by unfold lossJ;omega)
  obtain ⟨k⟩ := Seventeen.Locus.trace law j.clearClock j.orders scan mem start le_rfl (within_J lag) slack
  have charge : k.paid = 0 := by
    by_contra! nz
    have bad := le_of_add_le_add_left (k.timePaid.trans short)
    have one : (1:Time) ≤ k.paid := by exact_mod_cast (show 1 ≤ k.paid by omega)
    exact (beforeRelease j.s).not_ge ((le_mul_of_one_le_left zero_le one).trans bad)
  have len : k.length ≤ 43 := by
    have h := k.lengthPaid.trans (Nat.add_le_add_right (load_bound _ _) _)
    rwa [charge,zero_mul,add_zero,show healSpan = 43 by decide] at h
  have d : |k.old.x-pitch j o i| ≤ 43*(j.s.B:ℤ) :=
    k.trace.reach.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast len) (by positivity))
  obtain ⟨m,_,eq⟩ := Cradle.Splice.spot k.mem
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  rw [eq,show pitch j o m - pitch j o i = ((m:ℤ)-i)*j.s.B from by
    unfold pitch Nineteen.place;ring,abs_mul,abs_of_pos pos] at d
  have near : Stage.around i 43 m := by
    have dist := abs_le.mp (le_of_mul_le_mul_right d pos)
    unfold Stage.around;omega
  refine ⟨m,near,k.old.t,k.dates,?_⟩
  rw [←eq]
  exact ⟨k.mem,k.stop ⟨m,near,eq⟩⟩
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

