module

public import Mine.LipCall
public import Mine.LipHold
public import Mine.LipRay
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

/-! §17.2. Walking back from a member that is about to step. At a switch to an unmarked state with m counts
left, every earlier state within k lower dwells (m+k ≤ 65) was unmarked, had at most m+k counts left, was
free to step when read, carried the same age, and was not short of support on either side. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {a t w : Time}

/-- The support stored in this state is full on side r: 43 pitches or up to the member's own end. -/
def fullAt (z : Control.D j.s) (r : Bool) : Prop := Control.holds healSpan z r

structure Poised (j : Stage p d) (x : ℤ) (w : Time) (m : ℕ) (age : ℕ) : Prop where
  bare : (j.data x w).repair.frozen.val = 0
  count : (j.data x w).marchWait.val ≤ m
  still : (j.data x w).repair.age.on = age
  full : ∀ r, fullAt (j.data x w) r

theorem poised (k : ℕ) : ∀ {t : Time} {m : ℕ}, MemberRun j.A x a t → switch j.h x t →
    (j.data x t).repair.frozen.val = 0 → (j.data x t).marchWait.val = m → 0 < m → m+k ≤ 65 →
    ∀ w ∈ Set.Ico a t, t ≤ w+(k:Time)*j.M.P.lower →
      Poised j x w (m+k) (j.data x t).repair.age.on := by
  have reg : Regular j.M.L.vacancy j.M.B j.h := j.ground.regular
  induction k with
  | zero => intro t m _ _ _ _ _ _ w hw short; simp at short; exact (hw.2.not_ge short).elim
  | succ k ih =>
    intro t m run sw bare count pos room w hw short
    have ck := run.tests t ⟨run.first,le_rfl⟩
    obtain ⟨r,stamp,rb,top⟩ := prior reg.finite (zero_le.trans_lt (hw.1.trans_lt hw.2)) sw
    have base : j.h x (max a r) = j.h x r :=
      throughout reg.right rb (le_max_right a r) (max_lt (hw.1.trans_lt hw.2) rb.1)
    have inside : max a r ∈ Set.Icc a t := ⟨le_max_left _ _,max_le run.first rb.1.le⟩
    have memr : (j.data x r).kind = .member := by
      have := run.live _ inside
      change (j.data x (max a r)).kind = .member at this
      unfold data at *
      rwa [base] at this
    have occ := (p.present j.n _).mpr (memr.trans_ne (by decide))
    obtain ⟨u,ru,lag,age,eq,act⟩ := observation j.ok.2 reg.right reg.finite stamp rb occ ck
    have follow := j.physical _ _ _ act
    have here : (j.data x u) = j.data x r := congrArg (fun q => (j.cell q).2) eq
    have now : (j.data x t).kind = .member := run.live t ⟨run.first,le_rfl⟩
    have m₀ : (j.inputAt x u).center.2.kind = .member := by change (j.data x u).kind = _; rw [here]; exact memr
    obtain ⟨mark,one,same⟩ := LipCount.low_call follow m₀ now
      (show (j.data x t).marchWait.val ≤ 64 by omega)
    change (j.data x u).marchWait.val = (j.data x t).marchWait.val+1 at one
    have deep := LipCount.supported follow m₀ now bare
    change (j.data x u).repair.frozen.val = 0 at mark
    change (j.data x t).repair.age = (j.data x u).repair.age at same
    rw [here] at mark one same
    have solid : ∀ q, fullAt (j.data x r) q := by
      intro q
      have h := deep q
      change ¬((j.data x u).marchWait.val ≤ pause ∧ ((j.data x u).depth q).val < healSpan ∧
        (((j.data x u).depth q).val:ℤ) < Control.roomAt j.s (j.data x u).core.val.addr.val q) at h
      rw [here] at h
      have mid : pause = 65 := rfl
      unfold fullAt Control.holds
      by_contra no
      exact h ⟨by omega,by omega,by omega⟩
    rcases le_or_gt r w with rw|wr
    · have e : j.data x w = j.data x r := by
        exact congrArg (fun q => (j.cell q).2) (throughout reg.right rb rw hw.2)
      exact ⟨by rw [e]; exact mark,by rw [e]; omega,by rw [e,same],by rw [e]; exact solid⟩
    have far := Fourteen.lower j.ok.2 stamp rb occ (own_guard _ ck)
    have ar : a ≤ r := hw.1.trans wr.le
    have q := ih (t:=r) (m:=m+1) (run.until ar rb.1.le) stamp mark (by omega) (by omega) (by omega) w ⟨hw.1,wr⟩ (by
        rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at short
        exact le_of_add_le_add_right (far.trans short))
    rw [same]
    exact ⟨q.bare,by have := q.count; omega,q.still,q.full⟩
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.poised
