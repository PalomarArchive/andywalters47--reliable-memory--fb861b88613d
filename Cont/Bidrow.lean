module

public import Cont.Sendrow
public import Cont.Dryzone
public import Cont.Outcome
public import Cont.Fates

/-! **The row of a base which bids.** A base with a candidate in the lookback of every date of a window has a full row again and again,
so no conversion takes place there. Its row does not get the order to retire. So the captures follow one another, and a stretch ends
soon after each date of the window. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot
open Gacs.Paper.Frontier.Stage.Doom Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle Gap15 Control
open scoped Classical ENNReal
noncomputable section

section any
variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N n h u : ℕ}

theorem look_cast (s : Level) : (Nineteen.lookback s:Time) = ((2*(s.Q*highN s):ℕ):Time) := by
  unfold Nineteen.lookback highN
  congr 1
  ring

/-- **Support is a full row** less than two colony widths of upper dwells before. -/
theorem supported_row (s : Doom.supportedAt j z (date a n)) (late : 2*(j.s.Q*highN j.s) ≤ n) :
    ∃ m ≤ n, n < m+2*(j.s.Q*highN j.s) ∧ whole j z a m := by
  obtain ⟨v,v1,v2,cand⟩ := s
  obtain ⟨r,rfl⟩ := grid_candidate j.r j.h z j.gridline cand
  rw [look_cast] at v2
  unfold date at v1 v2
  have e1 : r ≤ a+n := by exact_mod_cast v1
  have e2 : a+n < r+2*(j.s.Q*highN j.s) := by exact_mod_cast v2
  obtain ⟨m,rfl⟩ : ∃ m, r = a+m := ⟨r-a,by omega⟩
  exact ⟨m,by omega,by omega,whole_of_cohort cand.2.2⟩

/-- A supported row has a claim near each later date. -/
theorem sentinel_of (sup : ∀ n, u ≤ n → n ≤ N → Doom.supportedAt j z (date a n)) :
    sentinel j z a (u+2702*(j.s.Q*highN j.s)) N := fun h h1 hN => by
  obtain ⟨m,m1,m2,w⟩ := supported_row (sup (h-2700*(j.s.Q*highN j.s)) (by omega) (by omega)) (by omega)
  have two := two_le j
  exact ⟨m,0,whole.claims w le_rfl (by omega),by omega,by omega⟩

/-- **No conversion to a supported base.** -/
theorem Clean.cold_of (C : Clean j z a N) (sup : ∀ n, u ≤ n → n ≤ N → Doom.supportedAt j z (date a n)) :
    ∀ h, u+600*(j.s.Q*highN j.s) ≤ h → h ≤ N → ¬hot j z a h := by
  intro h h1 hN on
  have two := (stages j.s).1
  have HX : 210*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ two
  obtain ⟨m,m1,m2,w⟩ := supported_row (sup (h-540*(j.s.Q*highN j.s)) (by omega) (by omega)) (by omega)
  obtain ⟨r,hr⟩ : ∃ r, h = r+590*(j.s.Q*highN j.s) := ⟨h-590*(j.s.Q*highN j.s),by omega⟩
  have e (i : ℕ) : date (a+r) i = date a (r+i) := date_shift ..
  have P : Clean j z (a+r) (590*(j.s.Q*highN j.s)) := C.part (by omega)
  have on1 : hot j z (a+r) (590*(j.s.Q*highN j.s)) := by
    unfold hot at on ⊢
    rwa [e,← hr]
  refine P.rowsites.before (m := m-r) (by unfold reachN; omega) le_rfl on1 (by unfold burst; omega) 0 ?_
  rw [e,show r+(m-r) = m by omega]
  exact whole.claims w le_rfl (by omega)

/-- The dates from the end of a stretch to the end of the support of a row with the order to retire. -/
def horizonN (j : Stage p d) : ℕ := tailN j+highN j.s+2*(j.s.Q*highN j.s)

end any

variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {lo hi : Time} {a N M m₀ : ℕ}

theorem horizon_date {a : ℕ} (i : ℕ) : horizon j.s (date a i) = date a (i+horizonN j) := by
  unfold horizon Doom.expiry horizonN
  rw [splitEnd_date,look_cast,← high_cast,date_add,date_add]
  push_cast
  ring

/-- **A supported row has no order to retire.** -/
theorem not_retired (b : Stretch j z lo hi (j.s.Q/2)) (paid : lo+(lead j.s:Time)*j.s.high ≤ hi)
    (clear : j.clearBand z lo (horizon j.s hi)) (sup : ∀ q, hi ≤ q → q ≤ horizon j.s hi → Doom.supportedAt j z q) :
    ¬Doom.agreed j z hi := fun gone =>
  Doom.blocked z (b.strip.expand (clearBand_mono clear le_rfl (le_horizon j.s hi))) (Assembly.receiver.room g)
    (fun q hq => sup q hq.1 hq.2) paid clear b.late gone (.inl le_rfl)

/-- **The capture behind a bid.** The row was captured at a date c before, and it was supported from c on. -/
theorem bid_capture {t : Time} (on : j.U.L.present (decoded j.r j.h z t)) :
    ∃ c ≤ t, captures j.r j.h z c ∧ ∀ q, c ≤ q → q ≤ t → Doom.supportedAt j z q := by
  obtain ⟨v,last,⟨c,cur,_⟩,_⟩ := Nineteen.actual j.r j.h j.gridline on
  obtain ⟨cap,cv,_,link⟩ := cur.1
  refine ⟨c,cv.trans last.1,cap,fun q q1 q2 => ?_⟩
  rcases le_or_gt q v with x|x
  · obtain ⟨y,_,y1,y2,k⟩ := link q ⟨q1,x⟩
    exact ⟨y,y1,y2,k⟩
  · exact ⟨v,x.le,q2.trans_lt last.2.1,last.2.2.1⟩

/-- **A settled row before the bid.** Either the ground is long enough for one round before T, or the base was bare at the start. From
the settled date to T the base is supported. -/
theorem start_row (C : Clean j z a N) (A : armSites j z a N) (dry : j.rimClear z lo (date a N)) (l : lo+j.s.high < date a 0)
    (wide : 160000000000000000 ≤ j.s.Q) {T : ℕ} (TN : T ≤ N) (on : j.U.L.present (decoded j.r j.h z (date a T)))
    (alt : openN j+700*(j.s.Q*highN j.s) ≤ T ∨ ∀ t ≤ date a (3*highN j.s), bare j z t) :
    ∃ m, highN j.s ≤ m ∧ m+2*highN j.s ≤ T ∧ Nineteen.settled j.r j.h z (date a (m+2*highN j.s)) ∧
      ∀ q, date a (m+2*highN j.s) ≤ q → q ≤ date a T → Doom.supportedAt j z q := by
  have H := highN_pos j
  have two := (stages j.s).1
  obtain ⟨c,cT,cap,sup⟩ := bid_capture on
  obtain ⟨r,hr⟩ := grid_candidate j.r j.h z j.gridline cap.1
  rcases le_or_gt (date a (3*highN j.s)) c with late|early
  · have : a+3*highN j.s ≤ r := by rw [hr] at late; unfold date at late; exact_mod_cast late
    obtain ⟨m,rfl⟩ : ∃ m, r = a+(m+2*highN j.s) := ⟨r-a-2*highN j.s,by omega⟩
    obtain rfl : c = date a (m+2*highN j.s) := hr
    exact ⟨m,by omega,date_le.mp cT,cap.2.1,sup⟩
  rcases alt with long|none
  swap
  · have w := whole_of_cohort (j := j) (z := z) (a := 0) (n := r) (by
      have := cap.1.2.2
      rw [hr] at this
      unfold date
      rwa [Nat.zero_add])
    have cl := whole.claims w (k := 0) le_rfl (by omega)
    unfold date at cl
    rw [Nat.zero_add,← hr] at cl
    exact (none c early.le 0 cl).elim
  have HX : 210*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ two
  obtain ⟨s,hs⟩ : ∃ s, s = 650*(j.s.Q*highN j.s) := ⟨_,rfl⟩
  have supN : ∀ n, 3*highN j.s ≤ n → n ≤ T → Doom.supportedAt j z (date a n) := fun n n1 n2 =>
    sup _ (early.le.trans (date_le.mpr n1)) (date_le.mpr n2)
  have CT : Clean j z a T := by have := C.part (m := 0) (n := T) (by omega); rwa [Nat.add_zero] at this
  have cold := CT.cold_of (u := 3*highN j.s) supN
  have e (i : ℕ) : date (a+s) i = date a (s+i) := date_shift ..
  have op : 3*highN j.s ≤ openN j := by unfold openN; omega
  have C2 : Clean j z (a+s) (T-s) := CT.part (by omega)
  have A2 : armSites j z (a+s) (T-s) :=
    armSites.shift (z := z) (fun b k kQ => site_trunc (A b k kQ) TN) (by omega)
  have top : date (a+s) (T-s) ≤ date a N := by rw [e]; exact date_le.mpr (by omega)
  rcases C2.opening A2 (fun x r v l h => dry x r v l (h.trans top)) (l.trans_le (by rw [e]; exact date_le.mpr (by omega))) wide (by omega)
    (fun h hN x => cold (s+h) (by omega) (by omega) (by
      unfold hot at x ⊢
      rwa [e] at x)) with br|⟨i,i1,i2,low⟩
  · exfalso
    obtain ⟨m,m1,m2,w⟩ := supported_row (supN T (by omega) le_rfl) (by omega)
    have := br (m-s) (by omega) (by omega)
    rw [e,show s+(m-s) = m by omega] at this
    exact this 0 (whole.claims w le_rfl (by omega))
  · refine ⟨s+i,by omega,by omega,?_,fun q q1 q2 => sup q (early.le.trans ((date_le.mpr (by omega)).trans q1)) q2⟩
    rwa [e,← add_assoc] at low

end
end Gacs.Paper.SteadyBirth
