module

public import Mine.Open
public import Mine.TracesCalm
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

/-! relight with `BayTied` replaced by facts about single refills of the scar's own interval. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section

/-- For strikes 22 pitches or more from both ends: around the scar's own interval the outside stands to the end of
slot 27, and then the single refills behave. -/
def BayLocal : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      offEnds e → ¬e.lit v → ∀ r', Inlet e r' →
        e.planted r' a (lastDate j v) ∧ (e.planted r' a (lastDate j v) →
          ∃ T : Finset Time, T.card ≤ 2 ∧ e.OpenFacts r' v T)

theorem still_of_local (duel : EndDuel) (work : BayLocal) {g : Goal}
    {j : Stage (Assembly.receiver.design g) g.val} (init : j.startBirth) {e : j.RecoveryWindow} (req : need e)
    {i v a b r} (rem : e.Remaining i v a b r) (off : offEnds e) (dark : ¬e.lit v) {r' : Rims j.s}
    (shape : Inlet e r') : ∃ n, 1 ≤ n ∧ n ≤ 26 ∧ e.Still r' a v n := by
  have large := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have paid := Stage.paid (Assembly.receiver.room g) j
  obtain ⟨out,rest⟩ := work g j init e req rem off dark r' shape
  obtain ⟨T,two,facts⟩ := rest out
  have dl : dusk j v ≤ lastDate j v := (dusk_last j v) ▸ le_self_add
  have out' : e.planted r' a (dusk j v) := fun k o z y => out k o z ⟨y.1,y.2.trans dl⟩
  have q := rem.toUrgent
  exact q.bay_still_of_free paid init large shape.bay out
    (q.root_stretch paid init large shape.bay out'
      (q.bay_settled_dry duel paid init large shape.bay shape.gap
        (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) out' dark)
      two (q.rooted paid init large shape.bay out' (q.local_of paid init large shape.bay out'
        (q.facts_of paid init large shape.bay out' facts))))

theorem near_still_of_local (duel : EndDuel) (work : BayLocal) : NearStill := by
  intro g j init e req i v a b r rem _ dark off
  obtain ⟨r',shape⟩ := locate_inlet rem.hitSite off
  obtain ⟨n,one,small,still⟩ := still_of_local duel work init req rem off dark shape
  exact ⟨r',shape.bay.shoal,n,one,by omega,still⟩

/-- relight's exact statement from the inputs that are still open, `BayTied` replaced by `BayLocal`. -/
theorem actual_of_six_local (work : BayLocal) (duel : EndDuel) (tight : NearBrinkArm) (reach : NearReachStill)
    (c : NearGaps) (d : NearEndSeams) : actualOn ‹_› := by
  have three : NearTipL := near_tip_of_turned
    (near_turned_of_arm (near_still_of_local duel work) tight reach) (near_seams_of (near_clocks_of_gaps c) d)
  intro g j init e req i v a b r rem _ _ _ _ _
  by_cases tip : nearTipL e
  · exact three g j init e req rem tip
  by_contra dark
  have off : offEnds e := fun k on bad => by
    by_contra! o
    exact tip ⟨k,on,bad,by omega⟩
  obtain ⟨r',shape⟩ := locate_inlet rem.hitSite off
  have gap := shape.gap
  have h := shape.bay.h
  have l : 130 ≤ r'.L := by
    by_contra! o
    exact tip ⟨r'.L,by omega,shape.first,.inl (by omega)⟩
  have hr : r'.R+130 ≤ j.s.Q := by
    by_contra! o
    exact tip ⟨r'.R-1,by omega,shape.last,.inr (by omega)⟩
  have large := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have paid := Stage.paid (Assembly.receiver.room g) j
  have lane : e.Lane r' := ⟨by omega,by omega,shape.bay.cover⟩
  obtain ⟨n,one,small,still⟩ := still_of_local duel work init req rem off dark shape
  exact dark (lit_of_calm init req rem tip lane l hr (by omega : n < 1100)
    (still.calm rem.toUrgent paid init large lane one (by omega)))
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_six_local
