module

public import Mine.NearFull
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

/-! The input `NearTipL` of `Mine/LongInput`, cut into two. The first asks for one slot in which every seat
of the row is held. The second is about a single open pair with at least 22 pitches on each side. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section

/-- Input 3a. A dark strike near an end has a slot in which every seat is held, with its own address, around
an opening with no struck pitch outside. If the opening reaches an end, its lip is past tick 48 at the reading. -/
def NearHeldSlots : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      ∃ r' : Rims j.s, e.nearClear r' ∧ 1 ≤ r'.length ∧ ∃ n < 1000, e.NearHeld r' a (slot j v n) ∧
        (r'.L = 0 ∨ r'.R = j.s.Q → ∀ m, lip (j:=j) r' m →
          48 < (Seventeen.row j.A e.y (j.observeAt (slot j v n) r') m).age.on)

/-- Input 3b. In such a slot no single open pair with 22 pitches on each side stays to the reading, while
every other pair is joined. -/
def NearSeams : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      ∀ r' : Rims j.s, e.nearClear r' → ∀ n < 1000, e.NearHeld r' a (slot j v n) →
      ∀ k, 21 ≤ k → k+23 ≤ j.s.Q → r'.L ≤ k+1 → k < r'.R →
      (∀ t ∈ Set.Icc (purged j.A (slot j v n)+349*j.s.high) (j.warmEnd (slot j v n) r'),
        ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y t m) →
      ∃ t ∈ Set.Icc (purged j.A (slot j v n)+41*j.s.high) (j.observeAt (slot j v n) r'), joint j.A e.y t k

theorem near_tip_of (one : NearHeldSlots) (two : NearSeams) : NearTipL := by
  intro g j init e req i v a b r rem tip
  by_contra dark
  obtain ⟨r',cover,len,n,idx,held,clock⟩ := one g j init e req rem tip dark
  have paid := Stage.paid (Assembly.receiver.room g) j
  obtain ⟨start,last⟩ := near_dates (j:=j) (r:=r') v idx
  rcases held.lit_or_seam rem.toUrgent paid cover len start last clock with done|⟨k,lo,hi,kl,kr,cut,row⟩
  · exact dark done
  obtain ⟨t,ht,meet⟩ := two g j init e req rem tip dark r' cover n idx held k lo hi kl kr row
  exact cut t ht meet

/-- relight's exact statement with the near-end input replaced by its two parts. -/
theorem actual_of_near (one : TracesL) (two : LongClocks) (a : NearHeldSlots) (b : NearSeams)
    (four : WideStrike) : actualOn ‹_› :=
  actual_of_long one two (near_tip_of a b) four
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.near_tip_of
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_near
