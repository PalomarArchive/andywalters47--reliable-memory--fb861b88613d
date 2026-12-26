module

public import Mine.WideClocks
public import Mine.WideMouth
public import Mine.TracesUse
public import Mine.TracesThree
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

/-! A strike of any width up to 21 of the actual machine, reduced to two facts about the scar's own band:
no refill that a lip reads alive is lost, and three slots in a row pass
without a loss inside. The opening is the scar itself. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section

theorem _root_.Gacs.Paper.Frontier.Stage.settled_width {D : Design} {δ : ℝ} (j : Stage D δ)
    (room : 400000000 ≤ D.plan.R) : 900000000000 ≤ j.s.Q := by
  change 900000000000 ≤ D.plan.R ^ (j.n+2)
  exact le_trans (show 900000000000 ≤ (400000000:ℕ)^2 by decide)
    ((Nat.pow_le_pow_left room 2).trans (Nat.pow_le_pow_right (by omega) (by omega)))

/-- The last date read below: the end of slot 27, about 1,520,015 dwells after the strike. -/
def lastDate {D : Design} {δ : ℝ} (j : Stage D δ) (v : Time) : Time := slot j v 27+3700*j.s.high

theorem last_date {D : Design} {δ : ℝ} (j : Stage D δ) (v : Time) :
    lastDate j v ≤ v+1529000*j.s.high := by
  unfold lastDate RecoveryWindow.slot
  rw [show v+45490*j.s.high+((27:ℕ):Time)*(54475*j.s.high)+3700*j.s.high = v+1520015*j.s.high by
    push_cast; ring]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

/-- A calm slot relights, at every width. -/
theorem lit_of_calm {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (init : j.startBirth)
    {e : j.RecoveryWindow} (req : need e) {i v a b r} (rem : e.Remaining i v a b r)
    (tip : ¬nearTipL e) {r' : Rims j.s} (shape : e.Lane r') (l : 130 ≤ r'.L) (hr : r'.R+130 ≤ j.s.Q)
    {n : ℕ} (idx : n < 1100) (calm : e.Calm r' a (slot j v n)) : e.lit v := by
  by_contra dark
  have paid := Stage.paid (Assembly.receiver.room g) j
  have q := rem.toUrgent
  rcases calm.lit_or_split q paid init
    (le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)) shape idx with done|⟨row,cut⟩
  · exact dark done
  obtain ⟨k,_,kl,kr,see⟩ := calm.seam q paid shape idx row cut
  have joined := fun t ht => (see t ht).2
  obtain ⟨s,lo,hi,start₀,gap⟩ := long_clocks_all g j init e req rem tip dark r' shape l hr n idx calm
    row k kl kr joined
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

/-- The two facts for one strike and the band of its scar. -/
structure bandFacts {D : Design} {δ : ℝ} {j : Stage D δ} (e : j.RecoveryWindow) (r : Rims j.s)
    (v a : Time) : Prop where
  live : e.liveFaces r a (lastDate j v)
  quiet : e.planted r a (lastDate j v) → ∃ m ≤ 23, ∀ i ≤ 2, ¬e.hit r v (m+1+i)

def BandInput : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ¬nearTipL e → ¬e.lit v → ∀ r', e.Band r' → bandFacts e r' v a

/-- The opening never exceeds the scar's band, up to the end of slot 27. Any width. -/
theorem band_stands {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (init : j.startBirth)
    {e : j.RecoveryWindow} {i v a b r} (rem : e.Remaining i v a b r) (tip : ¬nearTipL e)
    {r' : Rims j.s} (band : e.Band r')  (live : e.liveFaces r' a (lastDate j v)) :
    130 ≤ r'.L ∧ r'.R+130 ≤ j.s.Q ∧ e.planted r' a (lastDate j v) := by
  have large := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have paid := Stage.paid (Assembly.receiver.room g) j
  have gap := band.gap
  have h := band.h
  have l : 130 ≤ r'.L := by
    by_contra! o
    exact tip ⟨r'.L,by omega,band.first,.inl (by omega)⟩
  have hr : r'.R+130 ≤ j.s.Q := by
    by_contra! o
    exact tip ⟨r'.R-1,by omega,band.last,.inr (by omega)⟩
  have wide : 900000000000 ≤ j.s.Q := Stage.settled_width j large
  exact ⟨l,hr,rem.toUrgent.planted_live paid ⟨band.l,band.h,band.cover⟩ gap l hr
    (rem.toUrgent.late_start paid init large) wide live (last_date j v)⟩

theorem lit_of_live (work : BandInput) (g : Goal)
    (j : Stage (Assembly.receiver.design g) g.val) (init : j.startBirth)
    (e : j.RecoveryWindow) (req : need e) {i v a b r} (rem : e.Remaining i v a b r)
    (tip : ¬nearTipL e) : e.lit v := by
  by_contra dark
  have large := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have paid := Stage.paid (Assembly.receiver.room g) j
  have edge : ¬e.nearEdge := fun ⟨k,on,bad,far⟩ => tip ⟨k,on,bad,by omega⟩
  obtain ⟨r',band⟩ := locate_band rem.hitSite edge
  have facts := work g j init e req rem tip dark r' band
  obtain ⟨l,hr,out⟩ := band_stands init rem tip band facts.live
  obtain ⟨m,small,clean⟩ := facts.quiet out
  have shape : e.Lane r' := ⟨band.l,band.h,band.cover⟩
  have still := still_of_three rem.toUrgent paid init large shape (m:=m) (by omega)
    (fun k o z y => out k o z ⟨y.1,y.2.trans (add_le_add_left (slot_mono j v (by omega)) _)⟩) clean
  exact dark (lit_of_calm init req rem tip shape l hr (by omega : m+2 < 1100)
    (still.calm rem.toUrgent paid init large shape (by omega) (by omega)))

/-- A wide strike, and relight itself, from the two facts and the strikes near an end. -/
theorem wide_of_live (work : BandInput) (three : NearTipL) : WideStrike := by
  intro g j init e req i v a b r rem _ _
  by_cases tip : nearTipL e
  · exact three g j init e req rem tip
  exact lit_of_live work g j init e req rem tip

theorem actual_of_live (work : BandInput) (three : NearTipL) : actualOn ‹_› := by
  intro g j init e req i v a b r rem _ _ _ _ _
  by_cases tip : nearTipL e
  · exact three g j init e req rem tip
  exact lit_of_live work g j init e req rem tip
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.band_stands
#print axioms Gacs.Paper.Frontier.GTargets.wide_of_live
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_live
