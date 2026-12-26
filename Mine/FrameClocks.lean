module

public import Mine.FrameBuild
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

/-! The seam clocks from the rim bound, up to one case: a lip near age 0 and a pitch on the final tick
at every date of the slot. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section

/-- The heights 62 pitches out are within 125 during the whole of a calm slot. -/
theorem seam_gap (bound : Stage.RimBound) (g : Goal) (j : Stage (Assembly.receiver.design g) g.val)
    (init : j.startBirth) (e : j.RecoveryWindow) {i v a b r} (rem : e.Remaining i v a b r) (r' : Rims j.s)
    (shape : e.Lane r') (l : 130 ≤ r'.L) (hr : r'.R+130 ≤ j.s.Q) (n : ℕ) (idx : n < 1100)
    (calm : e.Calm r' a (slot j v n)) (k : ℕ) (kl : r'.L ≤ k+1) (kr : k < r'.R) :
    ∀ t ∈ Set.Icc (purged j.A (slot j v n)) (j.observeAt (slot j v n) r'),
      |axis (plate j e.y t (k-62))-axis (plate j e.y t (k+63))| ≤ 125 := by
  intro t ht
  have paid := Stage.paid (Assembly.receiver.room g) j
  have q := rem.toUrgent
  have wide := rem.wide_opening shape.cover
  unfold Rims.length at wide
  obtain ⟨start,last⟩ := slot_dates (j:=j) (r:=r') v (by omega) (by omega) idx
  have clip : j.observeAt (slot j v n) r' ≤ j.warmEnd (slot j v n) r' := by
    rw [←observe_end]; exact le_self_add
  have late := q.late_start paid init
    (le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g))
  refine q.gap_of bound paid shape.cover (by omega) l hr late kl kr (ht.2.trans (clip.trans last))
    (fun m o w y => calm.outside m o w ⟨y.1,y.2.trans (ht.2.trans clip)⟩) ?_
  exact ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans start).trans
    (le_self_add.trans ht.1)

/-- The case left open: at every usable date a lip is at age 28 or less and, within two dwells, some
pitch is on the final tick. The seam heights are close all the time. -/
def WrapSeam : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ¬nearTipL e → ¬wide e → ¬e.lit v → ∀ r', e.Lane r' → 130 ≤ r'.L → r'.R+130 ≤ j.s.Q →
      ∀ n < 1100, e.Calm r' a (slot j v n) →
      e.occupied (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r') →
      ∀ k, r'.L ≤ k+1 → k < r'.R →
      (∀ t ∈ Set.Icc (j.observeAt (slot j v n) r') (j.warmEnd (slot j v n) r'),
        ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y t m) →
      (∀ t ∈ Set.Icc (purged j.A (slot j v n)) (j.observeAt (slot j v n) r'),
        |axis (plate j e.y t (k-62))-axis (plate j e.y t (k+63))| ≤ 125) →
      ¬∀ s, purged j.A (slot j v n)+349*j.s.high ≤ s → s+3590*j.s.high ≤ j.observeAt (slot j v n) r' →
        ¬(28 < (plate j e.y s (r'.L-1)).age.on ∧ 28 < (plate j e.y s r'.R).age.on) ∧
        ∃ w ∈ Set.Ico s (s+2*j.s.high), ∃ m < j.s.Q, j.s.U-1 ≤ (plate j e.y w m).age.on

theorem long_clocks_of (h : Stage.RimBound) (wrap : WrapSeam) : LongClocks := by
  intro g j init e req i v a b r rem tip w dark r' shape l hr n idx calm row k kl kr joined
  have gap := seam_gap h g j init e rem r' shape l hr n idx calm k kl kr
  by_contra none
  refine wrap g j init e req rem tip w dark r' shape l hr n idx calm row k kl kr joined gap
    fun s lo hi => ?_
  have mid : s+3076*j.s.high ∈ Set.Icc (purged j.A (slot j v n)) (j.observeAt (slot j v n) r') :=
    ⟨le_self_add.trans (lo.trans le_self_add),
      (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans hi⟩
  refine ⟨fun lips => none ⟨s,lo,hi,.inl lips,gap _ mid⟩,?_⟩
  by_contra! young
  exact none ⟨s,lo,hi,.inr young,gap _ mid⟩
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.seam_gap
#print axioms Gacs.Paper.Frontier.GTargets.long_clocks_of
