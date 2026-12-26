module

public import Four22.Pin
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

/-! The two exteriors and the four-input implication, with the original
TipOrLate and the physical recovery conclusion left in place. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
    {i : ℕ} {v a b : Time} {r : Rims j.s}

/-- Both 22-pitch margins pay the age upgrade on the actual inlet. -/
theorem inlet_planted (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (shape : Inlet e r) :
    e.planted r a (lastDate j v) :=
  bay_age_of_hold q f init big shape
    (q.held_exterior f init big shape.bay.cover.near_clear
      ⟨.inr shape.bay.l,.inr shape.bay.h⟩ (last_date j v))

/-- The same inlet keeps each true tip through clearance. -/
theorem inlet_unclipped (shape : Inlet e r) (outside : e.planted r a (lastDate j v)) :
    ¬Spread.clipped e v a := by
  rintro ⟨k,on,tip,scar|loss⟩
  · have side : k < r.L ∨ r.R ≤ k := by
      have L := shape.bay.l
      have R := shape.bay.h
      unfold outer at tip
      omega
    exact shape.bay.cover.near_clear k on side scar
  have side : k < r.L ∨ r.R ≤ k := by
    have L := shape.bay.l
    have R := shape.bay.h
    unfold outer at tip
    omega
  obtain ⟨w,when₀,_,lost,_⟩ := loss.2.2
  have time : Spread.start j v ≤ lastDate j v := by
    change v+45490*j.s.high+5700*j.s.high ≤ _
    unfold lastDate RecoveryWindow.slot
    rw [←NNReal.coe_le_coe]
    push_cast
    linarith only [j.s.high.coe_nonneg]
  exact lost (outside k ⟨on,side⟩ w ⟨when₀.1.le,when₀.2.trans time⟩).1

/-- In particular every dark inlet has an actual later loss. No bound
relative to lastDate is asserted for the time of that loss. -/
theorem snap_of_late (work : LateSnap) : BaySnap := by
  intro g j init e req i v a b r rem off dark window shape
  have f := Stage.paid (Assembly.receiver.room g) j
  have big := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have out := inlet_planted rem.toUrgent f init big shape
  refine ⟨out,fun seen => work g j init e req rem off dark window shape seen ?_⟩
  by_contra later
  have tips := inlet_unclipped shape out
  exact dark (Spread.lit_of_outside rem.toUrgent f init big
    (clearing_exterior g j init e req rem tips later) tips later)

/-- Either true-end aperture has the reserved age through lastDate.
No standing pitch on the short side is required. -/
theorem brink_planted (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (cover : e.nearClear r)
    (end₀ : (r.L = 0 ∧ r.R ≤ 21) ∨ (r.R = j.s.Q ∧ j.s.Q ≤ r.L+21)) :
    e.planted r a (lastDate j v) := by
  have size := q.core.size
  have room : rearRoom (j:=j) r := by unfold rearRoom; omega
  have seen := q.held_exterior f init big cover room (last_date j v)
  exact verge_age_of_hold q f init big cover end₀
    ((last_date j v).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)) seen

/-- Precisely the exterior component of Still at the end of slot n+1. -/
theorem still_outside (out : e.planted r a (lastDate j v)) {n : ℕ} (slot₀ : n ≤ 26) :
    e.planted r a (slot j v (n+1)+3700*j.s.high) := by
  have time : slot j v (n+1)+3700*j.s.high ≤ lastDate j v := by
    have le : n+1 ≤ 27 := by omega
    unfold lastDate RecoveryWindow.slot
    gcongr
  exact fun k pos t ht => out k pos t ⟨ht.1,ht.2.trans time⟩

/-- For any actual brink strike, select the terminal 21 pitches on
the struck side and supply both exterior conclusions on that opening. -/
theorem brink_exterior {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
    (init : j.startBirth) {e : j.RecoveryWindow} (q : e.Urgent i v a b) (edge : brink e) :
    ∃ r : Rims j.s, ((r.L = 0 ∧ r.R = 21) ∨ (r.R = j.s.Q ∧ r.L+21 = j.s.Q)) ∧
      e.Verge r ∧ e.planted r a (lastDate j v) ∧
      ∀ n ≤ 26, e.planted r a (slot j v (n+1)+3700*j.s.high) := by
  have size := q.core.size
  obtain ⟨r,border,clear⟩ : ∃ r : Rims j.s,
      ((r.L = 0 ∧ r.R = 21) ∨ (r.R = j.s.Q ∧ r.L+21 = j.s.Q)) ∧ e.nearClear r := by
    rcases edge with left|right
    · refine ⟨⟨0,21,by decide,by omega,by decide,fun _ _ => by decide⟩,.inl ⟨rfl,rfl⟩,?_⟩
      intro k on side h
      change k < 0 ∨ 21 ≤ k at side
      have := left k on h
      omega
    refine ⟨⟨j.s.Q-21,j.s.Q,by omega,le_rfl,by unfold delta; omega,
      fun _ _ => by unfold delta; omega⟩,.inr ⟨rfl,?_⟩,?_⟩
    · change j.s.Q-21+21 = j.s.Q
      omega
    intro k on side h
    change k < j.s.Q-21 ∨ j.s.Q ≤ k at side
    have := right k on h
    omega
  have f := Stage.paid (Assembly.receiver.room g) j
  have big := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have out := brink_planted q f init big clear (by omega)
  exact ⟨r,border,⟨by unfold Rims.length; omega,by omega,clear⟩,out,
    fun _ idx => still_outside out idx⟩

/-- The four sufficient inputs restore the actual physical two-dwell
claim on every clipped-tip or late-loss history. -/
theorem tip_late_of_four (work : LateSnap) (tight : NearBrinkOnce)
    (reach : NearReachWorn) (fresh : FreshEnds) : TipOrLate := by
  intro g j init e req i v a b r rem pending halt toll cases repeat₀
  apply actual_of_brim_done (snap_of_late work) tight reach
    (end_rest_of_stretched (stretched_of_fresh fresh))
    g j init e req rem pending halt toll _ repeat₀
  exact cases.elim Or.inl (fun h => .inr (.inr h))

end
end Gacs.Paper.Frontier.GTargets
