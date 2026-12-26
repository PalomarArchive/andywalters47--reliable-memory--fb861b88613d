module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactRefuge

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

/-- A small collar around a protected pitch shares its
actual lower observations at every sufficiently late date. -/
theorem Safe.band (zone : Safe (g:=g) j o t i) (atN : Stage.around i 1000 n)
    (floor : 2*j.s.high ≤ a) (endAt : b ≤ t) :
    Seventeen.Locus.Column j.A (pitch j o n) a b ∧
    ∀ v ∈ Set.Icc a b, viewed j.A (pitch j o n) v := by
  have ctr := zone.interior
  unfold Stage.inside at ctr
  unfold Stage.around at atN
  refine Ridge.localClean (by unfold Stage.inside;omega) ?_ floor endAt
  intro k close
  exact zone.strip k (by unfold Stage.around at close ⊢;omega)

/-- During a terminal stretch without an older nonmember,
the inward column tests can be applied to this one pitch. -/
theorem Safe.slices (zone : Safe (g:=g) j o t i) (floor : 2*j.s.high ≤ a)
    (no : ∀ r, Stage.around i 700 r → ∀ v ∈ Set.Icc a t, ¬stocked (g:=g) j o v r) :
    Slices j.A o (pitch j o i) true a t := by
  intro u w after ord stop span
  have inside := zone.interior
  have toward := zone.toward
  unfold Stage.inside at inside
  have sector₀ : sector j.s o (pitch j o i) true :=
    ⟨i,rfl,⟨by omega,by omega⟩,by simp only [ite_true];omega⟩
  have same (k : ℕ) : (Seventeen.Locus.ray j.s (pitch j o i) true).place k = pitch j o (i+k) := by
    simp [Seventeen.Locus.ray,pitch,Nineteen.place,Twelve.sign]; ring
  have take (k : ℕ) (lim : k ≤ 120) :=
    zone.band (n:=i+k) (by unfold Stage.around;omega) (floor.trans after) stop
  refine ⟨sector₀,ord,span,?_,?_,?_⟩
  · intro k lim;rw [same];exact (take k lim).1
  · intro k lim;rw [same];exact (take k lim).2
  intro k lim v date
  rw [same]
  exact fun base old => no (i+k) (by unfold Stage.around;omega) _
    ⟨(after.trans le_self_add).trans date.1,date.2.trans stop⟩ ⟨base,old⟩

theorem Safe.early (zone : Safe (g:=g) j o t i) (cap : captures j.r j.h o t)
    (floor : 2*j.s.high ≤ a) (start : a ≤ t)
    (no : ∀ r, Stage.around i 700 r → ∀ v ∈ Set.Icc a t, ¬stocked (g:=g) j o v r) :
    ∃ b ≤ t, a ≤ b ∧ b ≤ a+4000000000*j.s.high ∧ belonging j.A o (pitch j o i) b := by
  have row := (cap.2.1 t le_rfl le_self_add).1.cohort
  have ctr := zone.interior
  have yes := Sprout.stamped row (i:=i) (by unfold Stage.inside at ctr;omega)
  rcases le_total t (a+4000000000*j.s.high) with h|h
  · exact ⟨t,le_rfl,start,h,yes⟩
  obtain ⟨b,first,last,good⟩ :=
    Slices.earlier (zone.slices floor no) (j.slice_bound (Sprout.funds j)) yes (le_refl a) h
  exact ⟨b,last.trans h,first.le,last,good⟩
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

