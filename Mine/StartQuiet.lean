module

public import Mine.LipRoad
public import Mine.EarlyRim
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

/-! §17.2. The last part of a countdown: the column was unmarked at one age for the 30 dwells before, and the
last call but one read a neighbour with deep support. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Chain Gap15
open scoped Classical ENNReal Control
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {a u v w σ : Time} {q : Bool}

/-- With one count left, the column was unmarked, at this age and within 61 counts for 30 dwells. -/
theorem quiet (run : MemberRun j.A x a σ)
    (bare : (j.data x σ).repair.frozen.val = 0) (last : (j.data x σ).marchWait.val = 1)
    (hw : w ∈ Set.Icc a σ) (short : σ ≤ w+30*j.s.high) :
    (j.data x w).repair.frozen.val = 0 ∧ (j.data x w).repair.age.on = (j.data x σ).repair.age.on ∧
      (j.data x w).marchWait.val ≤ 61 := by
  have reg : Regular j.M.L.vacancy j.M.B j.h := j.ground.regular
  obtain ⟨t,tσ,sw,e,hi⟩ := latest reg.right reg.finite x σ
  have et : j.data x σ = j.data x t := by
    unfold data
    rw [e]
  rcases le_or_gt t w with tw|wt
  · have same : j.h x w = j.h x σ := by
      by_contra g
      obtain ⟨z,wz,zσ,s⟩ := change_between reg.right hw.2 (Ne.symm g)
      exact (tw.trans_lt wz).not_ge (hi _ zσ s)
    have ew : j.data x w = j.data x σ := by unfold data; rw [same]
    rw [ew]
    exact ⟨bare,rfl,by omega⟩
  have pay : t ≤ w+((60:ℕ):Time)*j.M.P.lower := by
    have h : 2*j.M.P.upper ≤ 3*j.M.P.lower := (limits j.s).2.2.2.2
    change σ ≤ w+30*j.M.P.upper at short
    rw [←NNReal.coe_le_coe] at h short tσ ⊢
    push_cast at h short tσ ⊢
    have := j.M.P.lower.coe_nonneg
    linarith
  have r := poised 60 (run.until (hw.1.trans wt.le) tσ) sw
    (by rw [←et]; exact bare) (m:=1) (by rw [←et]; exact last)
    (by norm_num) (by norm_num) w ⟨hw.1,wt⟩ pay
  exact ⟨r.bare,by rw [et]; exact r.still,r.count⟩

/-- A state of full support was written by a read whose neighbour was itself deep. -/
theorem deep_read {n : ℕ} (made : Gap15.producedAt j.A x u v) (live : (j.data x v).kind = .member)
    (deep : n+1 < Seventeen.depthAt j.A x v q) :
    n < Seventeen.depthAt j.A (Gap15.near j.A x q) u q := by
  have act : (j.A.F (j.A.h x v)).kind.live := by
    change (j.data x v).kind.live
    rw [live]; trivial
  have cap := ((j.A.F (j.A.h x v)).depth q).property.2
  unfold Seventeen.depthAt at deep ⊢
  have k := ((actualStrict j).watch (atTime j.A.h u) x _ made act q).1
  have test := k.high (deep.trans_le cap) deep
  obtain ⟨⟨⟨adj,_⟩,_⟩,far⟩ := test
  change (view j.A.M.L j.A.F j.A.M.B (atTime j.A.h u) x).adjacent q at adj
  rwa [(location j.A.M.L j.A.F adj).2.2] at far

/-- The input of a call with an unmarked output has full support, once its countdown is low. -/
theorem full_input (made : Gap15.producedAt j.A x u v) (here : (j.data x u).kind = .member)
    (now : (j.data x v).kind = .member) (bare : (j.data x v).repair.frozen.val = 0)
    (low : (j.data x u).marchWait.val ≤ 65) {n : ℕ} (small : n ≤ 43)
    (room : (n:ℤ) ≤ Control.roomAt j.s (j.data x u).repair.addr.val q) :
    n ≤ Seventeen.depthAt j.A x u q := by
  have h := LipCount.supported (j.physical (atTime j.h u) x _ made) here now bare q
  change ¬((j.data x u).marchWait.val ≤ pause ∧ ((j.data x u).depth q).val < healSpan ∧
    (((j.data x u).depth q).val:ℤ) < Control.roomAt j.s (j.data x u).repair.addr.val q) at h
  have mid : pause = 65 := rfl
  have hs : healSpan = 43 := rfl
  change n ≤ ((j.data x u).depth q).val
  by_contra no
  exact h ⟨by omega,by omega,by omega⟩
end
end Gacs.Paper.Frontier.Stage
