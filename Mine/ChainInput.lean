module

public import Mine.ChainHold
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

/-! `BayCrowd` from a smaller input: the anchors are asked only of refills whose donor's chain snapped at the birth, or
that saw an original band member retire. Losses elsewhere in the band around the birth no longer count. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k : ℕ} {a b c v w : Time} {e : j.RecoveryWindow} {r : Rims j.s}

/-- A sound birth: the donor's chain did not snap, and no original band member retires until the refill is lost. -/
def soundBirth (e : j.RecoveryWindow) (r : Rims j.s) (v a w : Time) (k : ℕ) : Prop :=
  ∃ g, dawn j v+j.s.high ≤ g ∧ g+46*j.s.high ≤ a ∧ e.unretired r v g w ∧ ∀ dir, ¬e.snapped r v g w a k dir

/-- `Anchors`, asked only of refills whose birth was not sound. -/
def Snaps (e : j.RecoveryWindow) (r : Rims j.s) (v : Time) (T : Finset Time) : Prop :=
  ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ dusk j v → e.Refill v k a t w → ¬e.soundBirth r v a w k → ∀ side,
    ¬supportsAt (Control.cells (j.readControl (Seventeen.baseAt j.A e.y k) t)) side →
      ((j.readControl (Seventeen.baseAt j.A e.y k) t).center.2.depth (!side)).val ≤ delta →
        e.nearRoot r v T (grace r k) w ∨ ∃ g, a ≤ g ∧ g+62*j.s.high ≤ t ∧ e.anchored r k g ∧ e.unretired r v g w

theorem Urgent.anchors_of_snaps (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) (seen : e.planted r c (dusk j v)) {T : Finset Time}
    (h : e.Snaps r v T) : e.Anchors r v T := by
  intro k a t w kl kr hw l side bare thin
  by_cases calm : e.soundBirth r v a w k
  · obtain ⟨g,late,ga,loyal,sound⟩ := calm
    have loss := q.refill_loss f init big lane seen hw kl kr le_rfl l
    have long : a+260*j.s.high < t := by
      obtain ⟨dir,u,born⟩ := l.born
      exact last_margin l.run (born_full f born).ge (q.loss_ready lane hw loss).1
    refine .inr ⟨a,le_rfl,(add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) a).trans long.le,
      q.anchored_of_chain f init big lane seen kl kr hw l late ga loyal sound,fun k t w' l r x => ?_⟩
    exact loyal k t w' l r ((le_self_add.trans ga).trans_lt x)
  exact h kl kr hw l calm side bare thin

/-- A quiet birth is sound, so `Snaps` asks less than `Crowds`. -/
theorem sound_of_quiet (h : e.quietBirth r v a w) : e.soundBirth r v a w k := by
  obtain ⟨g,late,ga,loyal,still⟩ := h
  refine ⟨g,late,ga,loyal,?_⟩
  rintro dir ⟨n,t',w',o,loss,go,oa,early,ow,-⟩
  have hw := still n t' w' loss (go.trans_lt ow)
  have : w' ≤ a+4*j.s.high := (loss.act.short.le.trans (add_le_add_left (early.le.trans oa) _)).trans
    (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) a)
  exact hw.not_ge this

structure SnapFacts (e : j.RecoveryWindow) (r : Rims j.s) (v : Time) (T : Finset Time) : Prop where
  snaps : e.Snaps r v T
  tips : ∀ {k a t w s}, r.L ≤ k → k < r.R → w ≤ dusk j v → ∀ (h : e.Refill v k a t w), h.openOn s →
    (∃ o ∈ Set.Icc a t,
      (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) o)).healing.val = healSpan) → e.nearRoot r v T 1172 w
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical
noncomputable section

/-- `BayCrowd` with anchors asked only after a birth that was not sound. -/
def BaySnap : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      offEnds e → ¬e.lit v → ∀ r', Inlet e r' →
        e.planted r' a (lastDate j v) ∧ (e.planted r' a (lastDate j v) →
          ∃ T : Finset Time, T.card ≤ 2 ∧ e.SnapFacts r' v T)

theorem crowd_of_snap (work : BaySnap) : BayCrowd := by
  intro g j init e req i v a b r rem off dark r' shape
  obtain ⟨out,rest⟩ := work g j init e req rem off dark r' shape
  refine ⟨out,fun seen => ?_⟩
  obtain ⟨T,two,facts⟩ := rest seen
  have dl : dusk j v ≤ lastDate j v := (dusk_last j v) ▸ le_self_add
  have anchors : e.Anchors r' v T := rem.toUrgent.anchors_of_snaps (Stage.paid (Assembly.receiver.room g) j) init
    (le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)) shape.bay
    (fun k o z y => seen k o z ⟨y.1,y.2.trans dl⟩) facts.snaps
  exact ⟨T,two,⟨fun kl kr hw l _ side bare thin => anchors kl kr hw l side bare thin,facts.tips⟩⟩
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.sound_of_quiet
#print axioms Gacs.Paper.Frontier.GTargets.crowd_of_snap
