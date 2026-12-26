module

public import Mine.LongClock
public import Mine.SeamInput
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

/-! relight from four inputs, the clocks read 62 pitches out. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section

/-- A struck pitch lies within 132 of an end. -/
def nearTipL {D : Design} {δ : ℝ} {j : Stage D δ} (e : j.RecoveryWindow) : Prop :=
  ∃ k < j.s.Q, e.scar k ∧ (k < 132 ∨ j.s.Q ≤ k+132)

/-- Input 1. -/
def TracesL : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ¬nearTipL e → ¬wide e → ¬e.lit v → ∃ r', e.Lane r' ∧ 130 ≤ r'.L ∧ r'.R+130 ≤ j.s.Q ∧
        e.Traced r' v ∧ (∀ n < 1100, e.planted r' a (j.warmEnd (slot j v n) r')) ∧
        ∀ n < 1100, ¬Chain.LostBid j e.y r' (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r')

/-- Input 3. -/
def NearTipL : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → e.lit v


/-- Input 2, cut down to clocks. -/
def LongClocks : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ¬nearTipL e → ¬wide e → ¬e.lit v → ∀ r', e.Lane r' → 130 ≤ r'.L → r'.R+130 ≤ j.s.Q →
      ∀ n < 1100, e.Calm r' a (slot j v n) →
      e.occupied (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r') →
      ∀ k, r'.L ≤ k+1 → k < r'.R →
      (∀ t ∈ Set.Icc (j.observeAt (slot j v n) r') (j.warmEnd (slot j v n) r'),
        ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y t m) →
      ∃ s, purged j.A (slot j v n)+349*j.s.high ≤ s ∧
        s+3590*j.s.high ≤ j.observeAt (slot j v n) r' ∧
        ((28 < (plate j e.y s (r'.L-1)).age.on ∧ 28 < (plate j e.y s r'.R).age.on) ∨
          ∀ w ∈ Set.Ico s (s+2*j.s.high), ∀ m < j.s.Q, (plate j e.y w m).age.on < j.s.U-1) ∧
        |axis (plate j e.y (s+3076*j.s.high) (k-62))-
          axis (plate j e.y (s+3076*j.s.high) (k+63))| ≤ 125

/-- The seam clocks contradict a calm, full, unlit slot. -/
theorem no_long_seam (h : LongClocks) (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (init : j.startBirth)
    (e : j.RecoveryWindow) (req : need e) {i v a b r} (rem : e.Remaining i v a b r)
    (tip : ¬nearTipL e) (w : ¬wide e) (dark : ¬e.lit v) (r' : Rims j.s) (shape : e.Lane r') (l : 130 ≤ r'.L)
    (hr : r'.R+130 ≤ j.s.Q) (n : ℕ) (idx : n < 1100) (calm : e.Calm r' a (slot j v n))
    (row : e.occupied (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r'))
    (k : ℕ) (kl : r'.L ≤ k+1) (kr : k < r'.R)
    (joined : ∀ t ∈ Set.Icc (j.observeAt (slot j v n) r') (j.warmEnd (slot j v n) r'),
      ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y t m) : False := by
  obtain ⟨s,lo,hi,start₀,gap⟩ := h g j init e req rem tip w dark r' shape l hr n idx calm row k kl kr joined
  have paid := Stage.paid (Assembly.receiver.room g) j
  have q := rem.toUrgent
  have lone := calm.lone rem paid shape (by omega) (by omega) idx row kl kr joined dark
  obtain ⟨start,last⟩ := slot_dates (j:=j) (r:=r') v (by omega) (by omega) idx
  have clip : j.observeAt (slot j v n) r' ≤ j.warmEnd (slot j v n) r' := by
    rw [←observe_end]; exact le_self_add
  have as : a ≤ s := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    (le_self_add.trans (start.trans (le_self_add.trans (le_self_add.trans lo))))))
  have stop := hi.trans (clip.trans last)
  have seen : e.planted r' a (s+3590*j.s.high) :=
    fun n o t y => calm.outside n o t ⟨y.1,y.2.trans (hi.trans clip)⟩
  have solo := lone.shorter lo hi le_self_add
  refine q.no_long_clock shape.cover l hr kl kr solo as stop seen ⟨?_,gap⟩
  rcases start₀ with ⟨left,right⟩|young
  · exact q.long_young_of_lips shape.cover (by omega) (by omega) kl kr solo as stop seen left right
  exact young

/-- relight's exact statement from four inputs, the seam one being a clock comparison. -/
theorem actual_of_long (one : TracesL) (two : LongClocks) (three : NearTipL) (four : WideStrike) :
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
  obtain ⟨r',shape,l,h,tr,out,bids⟩ := one g j init e req rem tip w dark
  have l₀ : 0 < r'.L := by omega
  have h₀ : r'.R < j.s.Q := by omega
  obtain ⟨n,idx,calm⟩ := RecoveryWindow.calm_of_traced l₀ h₀ tr out bids
  rcases calm.lit_or_split q paid init
    (le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)) shape idx with done|⟨row,cut⟩
  · exact dark done
  obtain ⟨k,on,kl,kr,see⟩ := calm.seam q paid shape idx row cut
  exact no_long_seam two g j init e req rem tip w dark r' shape l h n idx calm row k kl kr
    (fun t ht => (see t ht).2)
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_long
