module

public import Gacs.Paper.S17.TipPressure
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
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
public import Finish.Climb

/-! §17.2. Bound the real age at a first-entry front, including any pending opening command. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

/-- Charge vertical time along the first member before
any outward grant becomes effective. An installation has
no older pending read. For an original member only a call
within the opening dwell can need separate pricing. -/
theorem flank_run {r : Bool} (on : k < j.s.Q)
    (safe : j.pitchGuard x a b) (ret : Retained j.A x a b)
    (start : a ≤ v) (vt : v ≤ t) (tb : t ≤ b) (limit : b ≤ a+100010*j.s.high)
    (live : member j.A (Seventeen.baseAt j.A x k) v)
    (clear : ∀ w ∈ Set.Ico v t, j.outwardClear x r k w)
    (initial : (stateRow j.r j.h x v k).age.on ≤ m)
    (pending : ¬ switch j.h (Seventeen.baseAt j.A x k) v →
      ∀ u ∈ Set.Icc v t, u < v+j.s.high → (stateRow j.r j.h x u k).age.on ≤ m) :
    (stateRow j.r j.h x t k).age.on < m+160000 := by
  let y := Seventeen.baseAt j.A x k
  let P := fun (n : ℕ) (z : Control.D j.s) =>
    z.kind = .member ∧ z.repair.addr.val = k ∧ z.repair.age.on ≤ m+n
  have facts (w : Time) (vw : v ≤ w) (wb : w ≤ b) :
      (j.data y w).kind = .member ∧ (j.data y w).repair.addr.val = k := by
    have l := ret.stays k on v start (vt.trans tb) live w vw wb
    exact ⟨l,ret.aligned k on w (start.trans vw) wb l⟩
  have init : P 0 (j.data y v) :=
    ⟨(facts v le_rfl (vt.trans tb)).1,(facts v le_rfl (vt.trans tb)).2,initial⟩
  have ok : j.fundedAt y v t P := by
    refine pay_calls P vt (fun u l h => safe k on u ⟨start.trans l.le,h.trans tb⟩) init ?_ ?_
    · intro n z g
      exact g.1.symm ▸ (by decide : Kind.member ≠ .vac)
    intro w l h _ u uw lag after act n _ prev
    have out := facts w l.le (h.trans tb)
    refine ⟨out.1,out.2,?_⟩
    rcases le_or_gt v u with vu|vu
    · have still := unopposed (clear u ⟨vu,uw.trans_le h⟩) prev.2.1
        (j.inputAt y u).center.2.depth
      exact (flank_ageOn prev.1 out.1 still act).trans (Nat.succ_le_succ prev.2.2)
    have old := pending (fun step => (after step).not_ge vu.le) w ⟨l.le,h⟩
      (lag.trans (add_lt_add_left vu _))
    exact old.trans (Nat.le_add_right _ _)
  obtain ⟨n,cost,e,_⟩ := ok
  have span : t ≤ v+100010*j.M.P.upper :=
    tb.trans (limit.trans (add_le_add_left start _))
  exact e.2.2.trans_lt (Nat.add_lt_add_left (flank_calls span cost) _)

end Stage

end
end Gacs.Paper.Frontier
