module

public import Mine.SeamClock

/-! The seam input of relight as one clock comparison. From one date s of the slot chosen freely, both lips of
the opening are past tick 28 at s (or no pitch is on the final tick for two dwells) and the heights 20
pitches out are within 41 at s+2773 dwells. The library's `Duel.sample` contradicts that. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section

/-- Input 2, cut down to clocks. -/
def SeamClocks : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ¬nearTip e → ¬wide e → ¬e.lit v → ∀ r', e.Lane r' → 46 ≤ r'.L → r'.R+46 ≤ j.s.Q →
      ∀ n < 1100, e.Calm r' a (slot j v n) →
      e.occupied (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r') →
      ∀ k, r'.L ≤ k+1 → k < r'.R →
      (∀ t ∈ Set.Icc (j.observeAt (slot j v n) r') (j.warmEnd (slot j v n) r'),
        ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y t m) →
      ∃ s, purged j.A (slot j v n)+349*j.s.high ≤ s ∧
        s+3119*j.s.high ≤ j.observeAt (slot j v n) r' ∧
        ((28 < (plate j e.y s (r'.L-1)).age.on ∧ 28 < (plate j e.y s r'.R).age.on) ∨
          ∀ w ∈ Set.Ico s (s+2*j.s.high), ∀ m < j.s.Q, (plate j e.y w m).age.on < j.s.U-1) ∧
        |axis (plate j e.y (s+2773*j.s.high) (k-20))-
          axis (plate j e.y (s+2773*j.s.high) (k+21))| ≤ 41

/-- The seam clocks contradict a calm, full, unlit slot. -/
theorem no_seam (h : SeamClocks) (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (init : j.startBirth)
    (e : j.RecoveryWindow) (req : need e) {i v a b r} (rem : e.Remaining i v a b r)
    (tip : ¬nearTip e) (w : ¬wide e) (dark : ¬e.lit v) (r' : Rims j.s) (shape : e.Lane r') (l : 46 ≤ r'.L)
    (hr : r'.R+46 ≤ j.s.Q) (n : ℕ) (idx : n < 1100) (calm : e.Calm r' a (slot j v n))
    (row : e.occupied (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r'))
    (k : ℕ) (kl : r'.L ≤ k+1) (kr : k < r'.R)
    (joined : ∀ t ∈ Set.Icc (j.observeAt (slot j v n) r') (j.warmEnd (slot j v n) r'),
      ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y t m) : False := by
  obtain ⟨s,lo,hi,start₀,gap⟩ := h g j init e req rem tip w dark r' shape l hr n idx calm row k kl kr joined
  have paid := Stage.paid (Assembly.receiver.room g) j
  have q := rem.toUrgent
  have lone := calm.lone rem paid shape l hr idx row kl kr joined dark
  obtain ⟨start,last⟩ := slot_dates (j:=j) (r:=r') v (by omega) (by omega) idx
  have clip : j.observeAt (slot j v n) r' ≤ j.warmEnd (slot j v n) r' := by
    rw [←observe_end]; exact le_self_add
  have as : a ≤ s := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    (le_self_add.trans (start.trans (le_self_add.trans (le_self_add.trans lo))))))
  have stop := hi.trans (clip.trans last)
  have seen : e.planted r' a (s+3119*j.s.high) :=
    fun n o t y => calm.outside n o t ⟨y.1,y.2.trans (hi.trans clip)⟩
  have solo := lone.shorter lo hi le_self_add
  refine q.no_clock shape.cover l hr kl kr solo as stop seen ⟨?_,gap⟩
  rcases start₀ with ⟨left,right⟩|young
  · exact q.young_of_lips shape.cover l hr kl kr solo as stop seen left right
  exact young

/-- relight's exact statement from four inputs, the seam one being a clock comparison. -/
theorem actual_of_clocks (one : Traces) (two : SeamClocks) (three : NearTip) (four : WideStrike) :
    actualOn ‹_› := by
  intro g j init e req i v a b r rem _ _ _ _ _
  by_cases tip : nearTip e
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
  exact no_seam two g j init e req rem tip w dark r' shape l h n idx calm row k kl kr
    (fun t ht => (see t ht).2)

/-- The field `hue` of `SeamLocal`, with no clock or marker assumption. -/
theorem seam_hue_field {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow} {i k n : ℕ}
    {v a b : Time} {r : Rims j.s} (q : e.Urgent i v a b) (shape : e.Lane r)
    (l : 46 ≤ r.L) (h : r.R+46 ≤ j.s.Q) (idx : n < 1100) (calm : e.Calm r a (slot j v n))
    (kr : k < r.R)
    (joined : ∀ t ∈ Set.Icc (j.observeAt (slot j v n) r) (j.warmEnd (slot j v n) r),
      ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y t m) :
    (plate j e.y (j.observeAt (slot j v n) r) k).color =
      (plate j e.y (j.observeAt (slot j v n) r) (k+1)).color := by
  obtain ⟨start,last⟩ := slot_dates (j:=j) (r:=r) v (by omega) (by omega) idx
  have clip : j.observeAt (slot j v n) r ≤ j.warmEnd (slot j v n) r := by
    rw [←observe_end]; exact le_self_add
  have as : a ≤ j.observeAt (slot j v n) r := le_self_add.trans (q.land.near.le.trans
    (q.land.drySide.le.trans (le_self_add.trans (start.trans
      (le_self_add.trans (observation_starts (j:=j) (r:=r) le_rfl))))))
  exact q.seam_hue shape.cover calm.outside (by omega) (by omega) (by omega) ⟨as,clip⟩
    (last.trans q.room.le) (joined _ ⟨le_rfl,clip⟩)

/-- The field `same` of `SeamLocal`, where the two lips are past tick 22 and the outside is past tick 0
over the two observation dwells. Without that a joined pair may be a cut pair. No marker rule. -/
theorem seam_same_field {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow} {i k n : ℕ}
    {v a b : Time} {r : Rims j.s} (q : e.Urgent i v a b) (shape : e.Lane r)
    (l : 46 ≤ r.L) (h : r.R+46 ≤ j.s.Q) (idx : n < 1100) (calm : e.Calm r a (slot j v n))
    (kl : r.L ≤ k+1) (kr : k < r.R)
    (joined : ∀ t ∈ Set.Icc (j.observeAt (slot j v n) r) (j.warmEnd (slot j v n) r),
      ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y t m)
    (lips : ∀ w ∈ Set.Ico (j.observeAt (slot j v n) r) (j.observeAt (slot j v n) r+2*j.s.high),
      22 < (plate j e.y w (r.L-1)).age.on ∧ 22 < (plate j e.y w r.R).age.on ∧
      ∀ m < j.s.Q, (m < r.L ∨ r.R ≤ m) → 0 < (plate j e.y w m).age.on) :
    ∀ w ∈ Set.Ico (j.observeAt (slot j v n) r) (j.observeAt (slot j v n) r+2*j.s.high),
      ∀ m, m+1 < j.s.Q → m ≠ k → commonOn (plate j e.y w m) (plate j e.y w (m+1)) := by
  intro w hw
  obtain ⟨start,last⟩ := slot_dates (j:=j) (r:=r) v (by omega) (by omega) idx
  have clip : w ≤ j.warmEnd (slot j v n) r := by
    rw [←observe_end]; exact hw.2.le
  have as : a ≤ j.observeAt (slot j v n) r := le_self_add.trans (q.land.near.le.trans
    (q.land.drySide.le.trans (le_self_add.trans (start.trans
      (le_self_add.trans (observation_starts (j:=j) (r:=r) le_rfl))))))
  obtain ⟨ll,lr,outer⟩ := lips w hw
  exact q.seam_layers shape.cover (by omega) (by omega) kl kr
    ⟨as.trans hw.1,clip.trans (last.trans q.room.le)⟩ (clip.trans last)
    (fun n o t y => calm.outside n o t ⟨y.1,y.2.trans clip⟩) ll lr (joined w ⟨hw.1,clip⟩) outer
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.no_seam
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_clocks
#print axioms Gacs.Paper.Frontier.GTargets.seam_hue_field
#print axioms Gacs.Paper.Frontier.GTargets.seam_same_field
