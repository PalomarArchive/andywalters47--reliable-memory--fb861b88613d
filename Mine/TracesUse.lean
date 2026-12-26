module

public import Mine.TracesStill
public import Mine.LongInput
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

/-! relight from a weaker input 1. `TracesL` asks for every loss to be near a first loss, for a standing
exterior in all 1,100 slots and for no lost bid in any slot. One window with constant membership is
enough, and lost bids need not be mentioned. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section

/-- Input 1, weakest form: in one slot-long window no member of the row is lost and none arrives. -/
def StillL : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ¬nearTipL e → ¬wide e → ¬e.lit v → ∃ r', e.Lane r' ∧ 130 ≤ r'.L ∧ r'.R+130 ≤ j.s.Q ∧
        ∃ n, 1 ≤ n ∧ n < 1100 ∧ e.Still r' a v n

/-- Input 1 by losses only: 23 slots in a row in which the band loses no member. -/
def QuietL : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ¬nearTipL e → ¬wide e → ¬e.lit v → ∃ r', e.Lane r' ∧ 130 ≤ r'.L ∧ r'.R+130 ≤ j.s.Q ∧
        ∃ m, 1 ≤ m ∧ m+22 < 1100 ∧ e.planted r' a (j.warmEnd (slot j v (m+22)) r') ∧
          ∀ i ≤ 22, ¬e.hit r' v (m+i)

theorem still_of_quiet (h : QuietL) : StillL := by
  intro g j init e req i v a b r rem tip w dark
  obtain ⟨r',shape,l,hr,m,one,room,out,clean⟩ := h g j init e req rem tip w dark
  obtain ⟨c,hc,still⟩ := still_of_stretch (by omega) (by omega) out clean
  exact ⟨r',shape,l,hr,m+c,by omega,by omega,still⟩

/-- At most 46 hit slots also suffice. -/
theorem quiet_of_traces (h : TracesL) : QuietL := by
  intro g j init e req i v a b r rem tip w dark
  obtain ⟨r',shape,l,hr,tr,out,_⟩ := h g j init e req rem tip w dark
  obtain ⟨m,one,room,free⟩ := quiet_stretch _
    ((few_of_traced (by omega) (by omega) tr).trans (by decide : 42 ≤ 46))
  exact ⟨r',shape,l,hr,m,one,room,out _ (by omega),fun i hi bad =>
    free i hi (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),bad⟩)⟩

/-- relight's exact statement, input 1 asking for one still window only. -/
theorem actual_of_still (one : StillL) (two : LongClocks) (three : NearTipL) (four : WideStrike) :
    actualOn ‹_› := by
  intro g j init e req i v a b r rem _ _ _ _ _
  by_cases tip : nearTipL e
  · exact three g j init e req rem tip
  have edge : ¬e.nearEdge := fun ⟨k,on,struck,far⟩ => tip ⟨k,on,struck,by omega⟩
  by_cases w : wide e
  · exact four g j init e req rem edge w
  by_contra dark
  have paid := Stage.paid (Assembly.receiver.room g) j
  have q := rem.toUrgent
  have large := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  obtain ⟨r',shape,l,h,n,one',idx,still⟩ := one g j init e req rem tip w dark
  have calm := still.calm q paid init large shape one' idx
  rcases calm.lit_or_split q paid init large shape idx with done|⟨row,cut⟩
  · exact dark done
  obtain ⟨k,on,kl,kr,see⟩ := calm.seam q paid shape idx row cut
  exact no_long_seam two g j init e req rem tip w dark r' shape l h n idx calm row k kl kr
    (fun t ht => (see t ht).2)

theorem actual_of_quiet (one : QuietL) (two : LongClocks) (three : NearTipL) (four : WideStrike) :
    actualOn ‹_› := actual_of_still (still_of_quiet one) two three four
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_still
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_quiet
#print axioms Gacs.Paper.Frontier.GTargets.quiet_of_traces
