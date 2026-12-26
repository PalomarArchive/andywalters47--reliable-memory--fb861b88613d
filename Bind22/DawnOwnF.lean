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

/-! A band at the left end of the row, from 26 dwells after the strike on: the mirror of the right end. Every own
member more than 20 pitches from the lip is tied through to the left end of the row, or through to the pitch after
the band, as long as it stands. The last pitch rests on the seed. -/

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
through to the left end of the row over the stretch, or through to the pitch after the band. -/
def LeftRoot (e : j.RecoveryWindow) (r : Rims j.s) (v G : Time) (n : ℕ) : Prop :=
  ∀ y z, v+26*j.s.high ≤ y → y ≤ z → z ≤ G → (∀ t ∈ Set.Icc y z, member j.A (Seventeen.baseAt j.A e.y n) t) →
    e.Own_w n y →
    (∀ t ∈ Set.Icc y z, ∀ k, k < n → e.tied k t) ∨ ∀ t ∈ Set.Icc y z, ∀ k, n ≤ k → k < r.R → e.tied k t

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (seen : e.heldFlanks r c (dusk55 j v)) (hL : r.L = 0) (roomR : r.R+22 ≤ j.s.Q) (size : r.R ≤ r.L+42)
  (free : ∀ k, k+22 ≤ r.R → ¬e.sore k) (GT : G ≤ dusk55 j v) (seed : e.SeedLeft r v G)
include q f init big seen hL roomR size free GT seed

/-- The claim for a pitch follows from the claim for the pitch after it. -/
theorem Urgent.left_step (nr : n+22 ≤ r.R)
    (prev : ∀ m, m = n+1 → m+22 ≤ r.R → e.LeftRoot r v G m) : e.LeftRoot r v G n := by
  intro y z lo yz zG stand own
  have wideQ : 210 ≤ j.s.Q := (stages j.s).1
  have cen : center j.s = (j.s.Q:ℤ)/2 := rfl
  have centre : ∀ k, k ≤ r.R → ¬Control.midway j.s (k:ℤ) := by
    intro k hk h
    unfold Control.midway at h
    rw [cen] at h
    omega
  have nQ : n < j.s.Q := by omega
  have z6 : z ≤ v+60000000*j.s.high := (zG.trans GT).trans (dusk_room55 j v)
  have okn := free n nr
  by_cases never : ∀ t ∈ Set.Icc (v+26*j.s.high) y, member j.A (Seventeen.baseAt j.A e.y n) t
  · left
    intro t ht k kn
    have all : ∀ t ∈ Set.Icc (v+26*j.s.high) z, member j.A (Seventeen.baseAt j.A e.y n) t := fun t ht =>
      (le_total t y).elim (fun l => never t ⟨ht.1,l⟩) (fun l => stand t ⟨l,ht.2⟩)
    have run := q.row_life nQ (stride (by norm_num) v) lo (yz.trans z6) (fun w hw => all w ⟨hw.1,hw.2.trans yz⟩)
    exact q.old_ties f (lo:=0) (hi:=n) (by omega) nQ z6 (fun k _ kh => free k (by omega))
      (.inl rfl) (.inr all) ⟨n,Nat.zero_le n,le_rfl,(RecoveryWindow.own_run_w f run).mpr own⟩
      (fun k _ kh => centre k (by omega)) t ⟨lo.trans ht.1,ht.2⟩ k (Nat.zero_le k) kn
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
  obtain rfl : dir = true := q.own_donor_left f nQ x26 x6 born ownx (by omega)
  simp only [Support.walk,ite_true] at don awake
  have allx : ∀ t ∈ Set.Icc x z, member j.A (Seventeen.baseAt j.A e.y n) t := fun t ht =>
    (le_total t y).elim (fun l => born.held t ⟨ht.1,l⟩) (fun l => stand t ⟨l,ht.2⟩)
  have x23 : v+23*j.s.high ≤ x := (stride (by norm_num) v).trans x26
  rcases Nat.eq_or_lt_of_le nr with base|step
  · have born' : Restored j.A (Seventeen.baseAt j.A e.y n) true u x z :=
      ⟨born.before,born.short,born.started,born.born,xy.trans yz,allx⟩
    have seed' := seed
    unfold SeedLeft at seed'
    rw [show r.R-22 = n by omega] at seed'
    have ties := seed' u x z born' x26 zG ownx
    have flank : ∀ t ∈ Set.Icc x z, member j.A (Seventeen.baseAt j.A e.y r.R) t := fun t ht =>
      q.flank_stands seen (by omega) (.inr le_rfl) (le_self_add.trans (x26.trans ht.1)) ((ht.2.trans zG).trans GT)
    have all := q.row_holds f (lo:=n) (hi:=r.R) (by omega) (by omega) x23 z6 (.inr allx) (.inr flank)
      ⟨n,le_rfl,by omega,ownx⟩ (fun t ht early => ties t ht (early.trans (stride (by norm_num) x)))
      (fun k _ kh => centre k kh)
    exact fun t ht => all t ⟨xy.trans ht.1,ht.2⟩
  have mr : n+1+22 ≤ r.R := by omega
  have ihm := prev (n+1) rfl mr
  have okm := free (n+1) mr
  have u26 : v+26*j.s.high ≤ u := by
    have : v+139*j.s.high+j.s.high < u+j.s.high := by
      calc v+139*j.s.high+j.s.high = v+140*j.s.high := by ring
        _ < x := xlate
        _ < _ := xu
    exact (stride (by norm_num) v).trans (lt_of_add_lt_add_right this).le
  have link : ∀ t ∈ Set.Icc x z, (∀ w ∈ Set.Icc x t, member j.A (Seventeen.baseAt j.A e.y (n+1)) w) →
      e.tied n t := by
    intro t ht kept
    have run := q.row_life nQ x23 ht.1 (ht.2.trans z6) (fun w hw => allx w ⟨hw.1,hw.2.trans ht.2⟩)
    exact ⟨allx t ht,kept t ⟨ht.1,le_rfl⟩,joint_contact.mpr
      (q.birth_link f init big (dir:=true) nQ off okm x26 (ht.2.trans z6) run fresh kept meet)⟩
  have lip : ∀ t, u ≤ t → t ≤ z → (∀ w ∈ Set.Icc u t, member j.A (Seventeen.baseAt j.A e.y (n+1)) w) →
      ∀ w ∈ Set.Icc u t, ∀ k, n+1 ≤ k → k < r.R → e.tied k w := by
    intro t ut tz st
    rcases ihm u t u26 ut (tz.trans zG) st don with far|near
    · exact (away (far u ⟨le_rfl,ut⟩ n (by omega)).1).elim
    exact near
  have donor : ∀ w ∈ Set.Icc u z, member j.A (Seventeen.baseAt j.A e.y (n+1)) w := by
    refine q.donor_stays f (k:=n+1) (by omega) ((stride (by norm_num) v).trans u26) z6 don awake
      (centre (n+1) (by omega)) ?_
    intro t ut tz st
    have ut' : u ≤ t := le_self_add.trans ut
    have xt : x ≤ t := by
      have : u+j.s.high ≤ u+41*j.s.high := by simpa using stride (j:=j) (by norm_num : (1:Time) ≤ 41) u
      exact xu.le.trans (this.trans ut)
    exact ⟨fun _ => link t ⟨xt,tz.le⟩ (fun w hw => st w ⟨ux.le.trans hw.1,hw.2⟩),
      fun _ => lip t ut' tz.le st t ⟨ut',le_rfl⟩ (n+1) le_rfl (by omega)⟩
  intro t ht k kn kR
  have xt : x ≤ t := xy.trans ht.1
  rcases Nat.lt_or_ge n k with l|l
  · exact lip z (ux.le.trans (xt.trans ht.2)) le_rfl donor t ⟨ux.le.trans xt,ht.2⟩ k l kR
  have same : k = n := by omega
  rw [same]
  exact link t ⟨xt,ht.2⟩ (fun w hw => donor w ⟨ux.le.trans hw.1,hw.2.trans ht.2⟩)

/-- Every pitch of the band more than 20 pitches from the lip satisfies the claim. -/
theorem Urgent.left_roots (nr : n+22 ≤ r.R) : e.LeftRoot r v G n := by
  have down : ∀ d n, n+22+d = r.R → e.LeftRoot r v G n := by
    intro d
    induction d with
    | zero =>
      intro n h
      exact q.left_step f init big seen hL roomR size free GT seed (by omega) (fun m hm mr => by omega)
    | succ d ih =>
      intro n h
      refine q.left_step f init big seen hL roomR size free GT seed (by omega) (fun m hm mr => ?_)
      rw [hm]
      exact ih (n+1) (by omega)
  exact down (r.R-(n+22)) n (by omega)

/-- The band at the left end of the row is rooted, in mirrored coordinates, at every date g from 26 dwells after
the strike on at which its members more than 20 pitches from the lip are own. -/
theorem Urgent.rooted_left (lo : v+26*j.s.high ≤ g) (gG : g+3*j.s.high ≤ G)
    (native : ∀ k, k+22 ≤ r.R → member j.A (Seventeen.baseAt j.A e.y k) g → e.Own_w k g) :
    Front.Rooted (1-(r.R:ℤ)) (1-(r.L:ℤ)) (j.s.high:ℝ) (g:ℝ) (fun m => e.WMem_w (-m)) (fun m => e.WTie_w (1-m)) := by
  intro n nl nr stand
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = -(k:ℤ) := ⟨(-n).toNat,by omega⟩
  have kr : k+22 ≤ r.R := by omega
  have kQ : k < j.s.Q := by omega
  have mem : ∀ t ∈ Set.Icc g (g+3*j.s.high), member j.A (Seventeen.baseAt j.A e.y k) t := by
    intro t ht
    have h := stand (t:ℝ) (by exact_mod_cast ht.1) (by exact_mod_cast ht.2)
    simp only [neg_neg] at h
    exact (wmem_iff_w kQ).mp h
  have date : ∀ u : ℝ, (g:ℝ) ≤ u → u ≤ (g:ℝ)+3*(j.s.high:ℝ) → ∃ t ∈ Set.Icc g (g+3*j.s.high), u = (t:ℝ) := by
    intro u gu ug
    obtain ⟨t,rfl⟩ := real_date gu
    exact ⟨t,⟨by exact_mod_cast gu,by exact_mod_cast ug⟩,rfl⟩
  rcases q.left_roots f init big seen hL roomR size free GT seed kr g (g+3*j.s.high) lo le_self_add gG mem
    (native k kr (mem g ⟨le_rfl,le_self_add⟩)) with far|near
  · left
    intro u gu ug m km mR
    obtain ⟨t,ht,rfl⟩ := date u gu ug
    show e.WTie_w (1-m) (t:ℝ)
    rcases eq_or_lt_of_le mR with top|low
    · rw [show 1-m = 0 by omega,wtie_zero_w]
      rcases Nat.eq_zero_or_pos k with z|pos
      · rw [←z]; exact mem t ht
      exact (far t ht 0 pos).1
    obtain ⟨i,hi⟩ : ∃ i : ℕ, 1-m = (i:ℤ)+1 := ⟨(-m).toNat,by omega⟩
    rw [hi]
    exact (wtie_iff_w (by omega)).mpr (far t ht i (by omega))
  right
  intro u gu ug m lm mk
  obtain ⟨t,ht,rfl⟩ := date u gu ug
  show e.WTie_w (1-m) (t:ℝ)
  obtain ⟨i,hi⟩ : ∃ i : ℕ, 1-m = (i:ℤ)+1 := ⟨(-m).toNat,by omega⟩
  rw [hi]
  exact (wtie_iff_w (by omega)).mpr (near t ht i (by omega) (by omega))
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
