module

public import Cut22.Births
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! The marking timer and the Die timer of a claim, in terms of the row. -/

@[expose] public section

namespace Gacs.Paper.Contested
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m b c : ℕ} {t v : Time} {dir : Bool}

namespace Window
variable {anchor : ℤ} (W : Window j z a N anchor)
include W

theorem arc (zone : anchor-308 ≤ k ∧ k ≤ anchor+308) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (bN : c ≤ N) (on : ∀ n, b ≤ n → n ≤ c → claim j z k (date a n)) :
    Locus.ServiceArc j.fields (pt j z k) (date a b) (date a c) := by
  refine ⟨j.ground,rfl,j.writes,j.clearClock.active,fun t h => ?_,fun t h => W.sees (by omega) (by omega) (by omega)
    ((date_le.mpr (Nat.zero_le _)).trans h.1) (h.2.trans (date_le.mpr bN))⟩
  obtain ⟨i,l,e,_,s⟩ := grid_of (j := j) h.1 h.2
  change (j.A.F (j.A.h (pt j z k) t)).kind = .member
  rw [s]
  exact (on i l e).1

omit W in
/-- The reads of the interval are the reads of its dates. -/
theorem ears {P : Ten.Input (Repair j.s) → Prop} (all : ∀ n, b ≤ n → n ≤ c → P (ear j z a n k)) :
    ∀ t ∈ Set.Icc (date a b) (date a c), P (j.fields.input (Gap15.Fields.nearby (A := j.A) (pt j z k) t)) := by
  intro t h
  obtain ⟨i,l,e,_,s⟩ := grid_of (j := j) h.1 h.2
  have row : atTime j.A.h t = atTime j.A.h (date a i) := funext s
  have := all i l e
  unfold ear heard Gap15.Fields.nearby at this
  unfold Gap15.Fields.nearby
  rwa [row]

/-- An unmarked claim which is never settled is marked within 3,200,007 upper dwells. -/
theorem waits (zone : anchor-308 ≤ k ∧ k ≤ anchor+308) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (cN : c ≤ N) (bc : b ≤ c)
    (all : ∀ n, b ≤ n → n ≤ c → claim j z k (date a n) ∧ ¬stamp j z a n k ∧ ¬∀ dir, Contested.inner j k dir →
      touch j z a n (edge k dir) ∧ load j z a n (mate k dir) ≤ load j z a n k) : c ≤ b+3200007*highN j.s := by
  by_contra! far
  have arc := W.arc (by omega) k0 kQ cN fun n l h => (all n l h).1
  refine (all c bc le_rfl).2.1 (arc.marked (ears (P := fun i => anyExposed i ∨ Fourteen.higher i) fun n l h => ?_) ?_)
  · by_contra q
    rw [not_or] at q
    exact (all n l h).2.2 fun dir i => W.settled (by omega) k0 kQ (by omega) (all n l h).1 i q.1 q.2
  · change ((a+b:ℕ):Time)+3200007*((highN j.s:ℕ):Time) ≤ ((a+c:ℕ):Time)
    exact_mod_cast (by omega : a+b+3200007*highN j.s ≤ a+c)

/-- A marked claim which is always open dies within 6,000 upper dwells. -/
theorem falls (zone : anchor-308 ≤ k ∧ k ≤ anchor+308) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (cN : c ≤ N)
    (all : ∀ n, b ≤ n → n ≤ c → claim j z k (date a n) ∧ stamp j z a n k ∧
      ∃ dir, Contested.inner j k dir ∧ ¬touch j z a n (edge k dir)) : c ≤ b+6000*highN j.s := by
  by_contra! far
  have arc := W.arc (by omega) k0 kQ cN fun n l h => (all n l h).1
  refine arc.dies (fun t h => ?_) (ears (P := anyExposed) fun n l h => ?_) ?_
  · obtain ⟨i,l,e,_,s⟩ := grid_of (j := j) h.1 h.2
    rw [s]
    exact (all i l e).2.1
  · obtain ⟨on,_,dir,i,no⟩ := all n l h
    by_contra q
    exact no (W.linked (by omega) k0 kQ (by omega) on i q)
  · change ((a+b:ℕ):Time)+6000*((highN j.s:ℕ):Time) ≤ ((a+c:ℕ):Time)
    exact_mod_cast (by omega : a+b+6000*highN j.s ≤ a+c)

end Window
end
end Gacs.Paper.Contested
