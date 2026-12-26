module

public import Mine.WideCore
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

/-! relight from three inputs: no separate case for scars of 20 or 21 pitches.
The opening can be taken to be the smallest band that holds the scar, whatever its width.
Nothing here proves the three inputs. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section

/-- Input 1 for every width. -/
def TracesAll : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ¬nearTipL e → ¬e.lit v → ∃ r', e.Lane r' ∧ 130 ≤ r'.L ∧ r'.R+130 ≤ j.s.Q ∧
        e.Traced r' v ∧ (∀ n < 1100, e.planted r' a (j.warmEnd (slot j v n) r')) ∧
        ∀ n < 1100, ¬Chain.LostBid j e.y r' (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r')

/-- Input 1 on the smallest band, with the exterior reduced to the two tests at its faces. -/
def TracesBand : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ¬nearTipL e → ¬e.lit v → ∀ r', e.Band r' →
        e.Traced r' v ∧ e.safeMouth r' v a b (v+60000000*j.s.high) ∧
        ∀ n < 1100, ¬Chain.LostBid j e.y r' (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r')

/-- Input 2 for every width. -/
def LongClocksAll : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ¬nearTipL e → ¬e.lit v → ∀ r', e.Lane r' → 130 ≤ r'.L → r'.R+130 ≤ j.s.Q →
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

/-- The band form gives the existence form. -/
theorem traces_of_band (work : TracesBand) : TracesAll := by
  intro g j init e req i v a b r rem tip dark
  have edge : ¬e.nearEdge := fun ⟨k,on,bad,far⟩ => tip ⟨k,on,bad,by omega⟩
  obtain ⟨r',band⟩ := locate_band rem.hitSite edge
  have shape : e.Lane r' := ⟨band.l,band.h,band.cover⟩
  have lo : 132 ≤ r'.L := by
    by_contra! z
    have := band.gap
    have := r'.inside
    exact tip ⟨r'.L,by omega,band.first,.inl z⟩
  have hi : r'.R+130 ≤ j.s.Q := by
    by_contra! z
    have := band.gap
    have := r'.inside
    exact tip ⟨r'.R-1,by omega,band.last,.inr (by omega)⟩
  obtain ⟨tr,mouth,bids⟩ := work g j init e req rem tip dark r' band
  have paid := Stage.paid (Assembly.receiver.room g) j
  refine ⟨r',shape,by omega,hi,tr,fun n idx => ?_,bids⟩
  have last := (slot_dates (j:=j) (r:=r') v (by omega) (by omega) idx).2
  exact fun k side u date => through_slots rem.toUrgent paid shape le_rfl mouth k side u
    ⟨date.1,date.2.trans last⟩

/-- One incident, from the first two inputs, whatever the width of its scar. -/
theorem lit_of_all (one : TracesAll) (two : LongClocksAll) (g : Goal)
    (j : Stage (Assembly.receiver.design g) g.val) (init : j.startBirth)
    (e : j.RecoveryWindow) (req : need e) {i v a b r} (rem : e.Remaining i v a b r)
    (tip : ¬nearTipL e) : e.lit v := by
  by_contra dark
  have paid := Stage.paid (Assembly.receiver.room g) j
  have q := rem.toUrgent
  obtain ⟨r',shape,l,hr,tr,out,bids⟩ := one g j init e req rem tip dark
  obtain ⟨n,idx,calm⟩ := RecoveryWindow.calm_of_traced (by omega) (by omega) tr out bids
  rcases calm.lit_or_split q paid init
    (le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)) shape idx with done|⟨row,cut⟩
  · exact dark done
  obtain ⟨k,_,kl,kr,see⟩ := calm.seam q paid shape idx row cut
  have joined := fun t ht => (see t ht).2
  obtain ⟨s,lo,hi,start₀,gap⟩ := two g j init e req rem tip dark r' shape l hr n idx calm row k kl kr joined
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

/-- relight's exact statement from three inputs. -/
theorem actual_of_wide_three (one : TracesAll) (two : LongClocksAll) (three : NearTipL) : actualOn ‹_› := by
  intro g j init e req i v a b r rem _ _ _ _ _
  by_cases tip : nearTipL e
  · exact three g j init e req rem tip
  exact lit_of_all one two g j init e req rem tip

/-- The old input 4 follows from the other three once their width hypothesis is dropped. -/
theorem wide_of_three (one : TracesAll) (two : LongClocksAll) (three : NearTipL) : WideStrike := by
  intro g j init e req i v a b r rem _ _
  by_cases tip : nearTipL e
  · exact three g j init e req rem tip
  exact lit_of_all one two g j init e req rem tip

theorem actual_of_band (one : TracesBand) (two : LongClocksAll) (three : NearTipL) : actualOn ‹_› :=
  actual_of_wide_three (traces_of_band one) two three
end
end Gacs.Paper.Frontier.GTargets
