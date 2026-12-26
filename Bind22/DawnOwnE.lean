module

public import Bind22.DawnOwnD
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

/-! A band at the right end of the row, from 26 dwells after the strike on. Every own member more than 20 pitches
from the lip is tied through to the end of the row, or through to the pitch before the band, as long as it stands.
By induction on the pitch: a member that was never away belongs to the old row; one born since is tied to its donor,
which stands and is tied through to the lip. The first pitch rests on the seed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n lo hi : ℕ} {a b c g o s t u v w x y z E G T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {dir side : Bool}

/-- An own member of pitch n, standing over a stretch of dates from 26 dwells after the strike on and by `G`, is tied
through to the right end of the row over the stretch, or through to the pitch before the band. -/
def RightRoot (e : j.RecoveryWindow) (r : Rims j.s) (v G : Time) (n : ℕ) : Prop :=
  ∀ y z, v+26*j.s.high ≤ y → y ≤ z → z ≤ G → (∀ t ∈ Set.Icc y z, member j.A (Seventeen.baseAt j.A e.y n) t) →
    e.Own_w n y →
    (∀ t ∈ Set.Icc y z, ∀ k, n ≤ k → k+1 < j.s.Q → e.tied k t) ∨
      ∀ t ∈ Set.Icc y z, ∀ k, r.L-1 ≤ k → k < n → e.tied k t

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (seen : e.heldFlanks r c (dusk55 j v)) (hR : r.R = j.s.Q) (roomL : 22 ≤ r.L) (size : r.R ≤ r.L+42)
  (free : ∀ k, r.L+21 ≤ k → k < j.s.Q → ¬e.sore k) (GT : G ≤ dusk55 j v) (seed : e.SeedRight r v G)
include q f init big seen hR roomL size free GT seed

/-- The claim for a pitch follows from the claim for the pitch before it. -/
theorem Urgent.right_step (nl : r.L+21 ≤ n) (nQ : n < j.s.Q)
    (prev : ∀ m, n = m+1 → r.L+21 ≤ m → e.RightRoot r v G m) : e.RightRoot r v G n := by
  intro y z lo yz zG stand own
  have wideQ : 210 ≤ j.s.Q := (stages j.s).1
  have cen : center j.s = (j.s.Q:ℤ)/2 := rfl
  have centre : ∀ k, r.L-1 ≤ k → ¬Control.midway j.s (k:ℤ) := by
    intro k hk h
    unfold Control.midway at h
    rw [cen] at h
    omega
  have z6 : z ≤ v+60000000*j.s.high := (zG.trans GT).trans (dusk_room55 j v)
  have okn := free n nl nQ
  by_cases never : ∀ t ∈ Set.Icc (v+26*j.s.high) y, member j.A (Seventeen.baseAt j.A e.y n) t
  · left
    intro t ht k kn kQ
    have all : ∀ t ∈ Set.Icc (v+26*j.s.high) z, member j.A (Seventeen.baseAt j.A e.y n) t := fun t ht =>
      (le_total t y).elim (fun l => never t ⟨ht.1,l⟩) (fun l => stand t ⟨l,ht.2⟩)
    have run := q.row_life nQ (stride (by norm_num) v) lo (yz.trans z6) (fun w hw => all w ⟨hw.1,hw.2.trans yz⟩)
    exact q.old_ties f (lo:=n) (hi:=j.s.Q-1) (by omega) (by omega) z6 (fun k kl kh => free k (by omega) (by omega))
      (.inr all) (.inl (by omega)) ⟨n,le_rfl,by omega,(RecoveryWindow.own_run_w f run).mpr own⟩
      (fun k kl _ => centre k (by omega)) t ⟨lo.trans ht.1,ht.2⟩ k kn (by omega)
  right
  push Not at never
  obtain ⟨o,ho,gone⟩ := never
  have late : v+140*j.s.high < o := by
    by_contra h
    exact gone (q.mild_stands nQ okn (le_self_add.trans ho.1) (not_lt.mp h))
  obtain ⟨dir,u,x,ox,xy,ux,xu,born,fresh,away,ownx,off,don,awake,meet⟩ :=
    q.own_birth f init big nQ okn ho.1 ho.2 (yz.trans z6) gone own
  have xlate : v+140*j.s.high < x := late.trans ox
  have x26 : v+26*j.s.high ≤ x := (stride (by norm_num) v).trans xlate.le
  have x6 : x ≤ v+60000000*j.s.high := xy.trans (yz.trans z6)
  obtain rfl : dir = false := q.own_donor_right f nQ x26 x6 born ownx (by omega)
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  simp only [Support.walk,Bool.false_eq_true,ite_false,Nat.add_sub_cancel] at don awake
  have allx : ∀ t ∈ Set.Icc x z, member j.A (Seventeen.baseAt j.A e.y (m+1)) t := fun t ht =>
    (le_total t y).elim (fun l => born.held t ⟨ht.1,l⟩) (fun l => stand t ⟨l,ht.2⟩)
  have x23 : v+23*j.s.high ≤ x := (stride (by norm_num) v).trans x26
  rcases Nat.eq_or_lt_of_le nl with base|step
  · have born' : Restored j.A (Seventeen.baseAt j.A e.y (m+1)) false u x z :=
      ⟨born.before,born.short,born.started,born.born,xy.trans yz,allx⟩
    have seed' := seed
    unfold SeedRight at seed'
    rw [base] at seed'
    have ties := seed' u x z born' x26 zG ownx
    have flank : ∀ t ∈ Set.Icc x z, member j.A (Seventeen.baseAt j.A e.y (r.L-1)) t := fun t ht =>
      q.flank_stands seen (by omega) (.inl (by omega)) (le_self_add.trans (x26.trans ht.1)) ((ht.2.trans zG).trans GT)
    have all := q.row_holds f (lo:=r.L-1) (hi:=m+1) (by omega) nQ x23 z6 (.inr flank) (.inr allx)
      ⟨m+1,by omega,le_rfl,ownx⟩ (fun t ht early => ties t ht (early.trans (stride (by norm_num) x)))
      (fun k kl _ => centre k kl)
    exact fun t ht => all t ⟨xy.trans ht.1,ht.2⟩
  have ml : r.L+21 ≤ m := by omega
  have ihm := prev m rfl ml
  have okm := free m ml (by omega)
  have u26 : v+26*j.s.high ≤ u := by
    have : v+139*j.s.high+j.s.high < u+j.s.high := by
      calc v+139*j.s.high+j.s.high = v+140*j.s.high := by ring
        _ < x := xlate
        _ < _ := xu
    exact (stride (by norm_num) v).trans (lt_of_add_lt_add_right this).le
  have link : ∀ t ∈ Set.Icc x z, (∀ w ∈ Set.Icc x t, member j.A (Seventeen.baseAt j.A e.y m) w) → e.tied m t := by
    intro t ht kept
    have run := q.row_life nQ x23 ht.1 (ht.2.trans z6) (fun w hw => allx w ⟨hw.1,hw.2.trans ht.2⟩)
    exact ⟨kept t ⟨ht.1,le_rfl⟩,allx t ht,joint_back.mpr
      (q.birth_link f init big (dir:=false) nQ off okm x26 (ht.2.trans z6) run fresh kept meet)⟩
  have lip : ∀ t, u ≤ t → t ≤ z → (∀ w ∈ Set.Icc u t, member j.A (Seventeen.baseAt j.A e.y m) w) →
      ∀ w ∈ Set.Icc u t, ∀ k, r.L-1 ≤ k → k < m → e.tied k w := by
    intro t ut tz st
    rcases ihm u t u26 ut (tz.trans zG) st don with far|near
    · exact (away (far u ⟨le_rfl,ut⟩ m le_rfl nQ).2.1).elim
    exact near
  have donor : ∀ w ∈ Set.Icc u z, member j.A (Seventeen.baseAt j.A e.y m) w := by
    refine q.donor_stays f (k:=m) (by omega) ((stride (by norm_num) v).trans u26) z6 don awake
      (centre m (by omega)) ?_
    intro t ut tz st
    have ut' : u ≤ t := le_self_add.trans ut
    have xt : x ≤ t := by
      have : u+j.s.high ≤ u+41*j.s.high := by simpa using stride (j:=j) (by norm_num : (1:Time) ≤ 41) u
      exact xu.le.trans (this.trans ut)
    exact ⟨fun _ => lip t ut' tz.le st t ⟨ut',le_rfl⟩ (m-1) (by omega) (by omega),
      fun _ => link t ⟨xt,tz.le⟩ (fun w hw => st w ⟨ux.le.trans hw.1,hw.2⟩)⟩
  intro t ht k kl kn
  have xt : x ≤ t := xy.trans ht.1
  rcases Nat.lt_or_ge k m with l|l
  · exact lip z (ux.le.trans (xt.trans ht.2)) le_rfl donor t ⟨ux.le.trans xt,ht.2⟩ k kl l
  have same : k = m := by omega
  rw [same]
  exact link t ⟨xt,ht.2⟩ (fun w hw => donor w ⟨ux.le.trans hw.1,hw.2.trans ht.2⟩)

/-- Every pitch of the band more than 20 pitches from the lip satisfies the claim. -/
theorem Urgent.right_roots (nl : r.L+21 ≤ n) (nQ : n < j.s.Q) : e.RightRoot r v G n := by
  induction n, nl using Nat.le_induction with
  | base => exact q.right_step f init big seen hR roomL size free GT seed le_rfl nQ (fun m h ml => by omega)
  | succ m ml ih =>
    refine q.right_step f init big seen hR roomL size free GT seed (by omega) nQ (fun k h kl => ?_)
    obtain rfl : m = k := by omega
    exact ih (by omega)

/-- The band at the right end of the row is rooted at every date g from 26 dwells after the strike on at which its
members more than 20 pitches from the lip are own. -/
theorem Urgent.rooted_right (lo : v+26*j.s.high ≤ g) (gG : g+3*j.s.high ≤ G)
    (native : ∀ k, r.L+21 ≤ k → k < r.R → member j.A (Seventeen.baseAt j.A e.y k) g → e.Own_w k g) :
    Front.Rooted (r.L:ℤ) (r.R:ℤ) (j.s.high:ℝ) (g:ℝ) e.WMem_w e.WTie_w := by
  intro n nl nr stand
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = (k:ℤ) := ⟨n.toNat,by omega⟩
  have kl : r.L+21 ≤ k := by omega
  have kQ : k < j.s.Q := by omega
  have mem : ∀ t ∈ Set.Icc g (g+3*j.s.high), member j.A (Seventeen.baseAt j.A e.y k) t := fun t ht =>
    (wmem_iff_w kQ).mp (stand (t:ℝ) (by exact_mod_cast ht.1) (by exact_mod_cast ht.2))
  have date : ∀ u : ℝ, (g:ℝ) ≤ u → u ≤ (g:ℝ)+3*(j.s.high:ℝ) → ∃ t ∈ Set.Icc g (g+3*j.s.high), u = (t:ℝ) := by
    intro u gu ug
    obtain ⟨t,rfl⟩ := real_date gu
    exact ⟨t,⟨by exact_mod_cast gu,by exact_mod_cast ug⟩,rfl⟩
  rcases q.right_roots f init big seen hR roomL size free GT seed kl kQ g (g+3*j.s.high) lo le_self_add gG mem
    (native k kl (by omega) (mem g ⟨le_rfl,le_self_add⟩)) with far|near
  · left
    intro u gu ug m km mR
    obtain ⟨t,ht,rfl⟩ := date u gu ug
    rcases eq_or_lt_of_le mR with top|low
    · rw [top,hR,wtie_top_w (by omega)]
      rcases Nat.lt_or_ge (k+1) j.s.Q with l|l
      · have := (far t ht (j.s.Q-2) (by omega) (by omega)).2.1
        rwa [show j.s.Q-2+1 = j.s.Q-1 by omega] at this
      rw [show j.s.Q-1 = k by omega]
      exact mem t ht
    obtain ⟨i,rfl⟩ : ∃ i : ℕ, m = (i:ℤ)+1 := ⟨(m-1).toNat,by omega⟩
    exact (wtie_iff_w (by omega)).mpr (far t ht i (by omega) (by omega))
  right
  intro u gu ug m lm mk
  obtain ⟨t,ht,rfl⟩ := date u gu ug
  obtain ⟨i,rfl⟩ : ∃ i : ℕ, m = (i:ℤ)+1 := ⟨(m-1).toNat,by omega⟩
  exact (wtie_iff_w (by omega)).mpr (near t ht i (by omega) (by omega))
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
