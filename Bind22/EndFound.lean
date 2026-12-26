module

public import Bind22.EndSeeded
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

/-! The quiet slot at a wide end by itself, without `EndTurns`: for a reading argument which needs only that five slots in
a row have no loss while the outside stands. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Gap15
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false

/-- A strike near an end, not wholly in the last 21 pitches, has a wide end opening whose outside stands to dusk55, swept from
51150 dwells after the strike to dusk55, and a quiet slot in it. The caller supplies `rim_never` and `seeds_of_binds`. -/
theorem early_found (span : HitTwelve) (rim : RimNever) (seeds : EndSeeds)
    (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (init : j.startBirth) (e : j.RecoveryWindow) (req : need e)
    {i : ℕ} {v a b : Time} {r : Rims j.s} (rem : e.Remaining i v a b r) (near : nearEnds e) (off : ¬brink e) :
    ∃ r' : Rims j.s, e.WideEnd r' ∧ e.heldFlanks r' a (dusk55 j v) ∧ j.Swept e.y r' (eve_w j v) (dusk55 j v) ∧
      ∃ m, 1 ≤ m ∧ m ≤ 990 ∧ e.quietAt r' v ∅ m ∧ slot j v (m+4)+3700*j.s.high ≤ dusk55 j v := by
  have q := rem.toUrgent
  have f := Stage.paid (Assembly.receiver.room g) j
  have big := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have size := q.core.size
  have some' : ∃ k < j.s.Q, e.scar k ∧ (k < 23 ∨ j.s.Q ≤ k+23) := by
    rcases near with no|⟨-,k,on,hit,side⟩
    · unfold offEnds at no
      push Not at no
      obtain ⟨k,on,hit,side⟩ := no
      exact ⟨k,on,hit,by by_contra! o; have := side (by omega); omega⟩
    exact ⟨k,on,hit,side⟩
  unfold brink at off
  push Not at off
  obtain ⟨⟨k,kQ,hk,k21⟩,⟨l,lQ,hl,l22⟩⟩ := off
  obtain ⟨r',shape,held⟩ := q.wide_end span f init big some' ⟨k,kQ,hk,k21⟩ ⟨l,lQ,hl,by omega⟩
  have seed := seeds g j init e req rem r' shape held
  have deep : 22 ≤ r'.length := by have := shape.long; unfold Rims.length; omega
  have clean := q.end_swept f init big shape.clear shape.edge deep shape.snug (apart_left k21 hk)
    (apart_right (by omega) hl) held
  have lends : j.Lends := lends_of_rule g j
  have edgeRim : ¬j.RimLate e.y (guardDate j v) (lastCount j v) := by
    refine rim g j init e req rem _ _ ?_ ?_
    · rw [show guardDate j v = v+51201*j.s.high by unfold guardDate dawn; ring]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    · exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have found : ∃ m, 1 ≤ m ∧ m ≤ 990 ∧ e.quietAt r' v ∅ m ∧ slot j v (m+4)+3700*j.s.high ≤ dusk55 j v := by
    have long := shape.long
    rcases shape.ends with ⟨hL,roomR,free⟩|⟨hR,roomL,free⟩
    · exact q.slot_left span f init big shape.clear held clean lends edgeRim hL (by omega) shape.size roomR long free
        (seed.2 hL)
    exact q.slot_right span f init big shape.clear held clean lends edgeRim hR (by omega) shape.size roomL long free
      (seed.1 hR)
  exact ⟨r',shape,held,clean,found⟩
end
end Gacs.Paper.Frontier.GTargets
