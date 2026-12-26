module

public import Cont.Cleared

/-! **A base beside a bidding sender does not start from a germ.** The letter which bids was captured at a date c. If the germ of a base z
near the sender o ripens at h before c, then o was bare shortly before h, so o converted between h and c. If it converted from an arm, its first
letter is dormant and stays for a period, so the letter of c would not bid. If it converted from a germ, that germ held the place of z, so z
was bare again after h. In every case an untouched z is bare soon after M (`Dryzone.calmed`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {x z o : ℤ} {A lo t u c c' : Time} {a N h h' m T M r₀ : ℕ} {k k' : ℤ}

/-- **The capture behind a bid, with its letter.** -/
theorem bid_letter {l : Bool} (b : bidsAt j z l t) : ∃ c ≤ t, captures j.r j.h z c ∧ fromRow j.r j.h z c ∉ j.U.L.latent ∧
    (∀ q, c ≤ q → q ≤ t → Doom.supportedAt j z q) ∧ ∀ w, c < w → w ≤ t → ¬captures j.r j.h z w := by
  obtain ⟨w,b⟩ := b
  obtain ⟨v,last,⟨c,cur,_⟩,eq⟩ := Nineteen.actual j.r j.h j.gridline b.1.1
  obtain ⟨cap,cv,_,link⟩ := cur.1
  have e : fromRow j.r j.h z v = fromRow j.r j.h z c :=
    (retained_at j.gridline cur).trans (retained_at j.gridline cap.self).symm
  refine ⟨c,cv.trans last.1,cap,?_,fun q q1 q2 => ?_,fun w cw wt k => ?_⟩
  rotate_left 2
  · rcases le_or_gt w v with x|x
    · exact cur.2 w cw ⟨k,x,cur.1.2.2.1.trans (add_le_add_left cw.le _),link.start_at cw.le k.1⟩
    · exact last.2.2.2 w x wt k.1
  · rw [← e,← eq]
    exact b.1.2
  rcases le_or_gt q v with x|x
  · obtain ⟨y,_,y1,y2,k⟩ := link q ⟨q1,x⟩
    exact ⟨y,y1,y2,k⟩
  · exact ⟨v,x.le,q2.trans_lt last.2.1,last.2.2.1⟩

/-- **Two captures of one base are a lower period apart.** -/
theorem capture_alone (room : Lift21.wideEnough ≤ j.s.plan.R) (cap : captures j.r j.h z c) (cap' : captures j.r j.h z c') (lt : c < c')
    (start : 3*j.s.high ≤ c) (clear : j.clearBand z u c') (l : u+56000001*j.s.high ≤ c) : c+j.s.next.low ≤ c' := by
  by_contra! near
  have st : Stage.Pending.seedAt j.s c+2*j.s.high = c := seed_date start
  have before : Stage.Pending.seedAt j.s c ≤ c := le_self_add.trans st.le
  have lead : u ≤ leadIn j.s c := by
    unfold leadIn
    refine le_tsub_of_add_le_right (le_trans ?_ l)
    gcongr
    norm_num
  have S := strip_upto room start cap.2.1 (clearBand_mono clear lead le_rfl) lt.le near
  have link : linkedDates j.r j.h z c c' := cohort.link (M := j.M) cap.1 j.ground.regular rfl rfl rfl j.ground.tests
    (fun b hb => (S.rows b ⟨before.trans hb.1,hb.2⟩).cohort)
    (fun b hb => reserve_of_clear clear (l.trans hb.1) hb.2)
  obtain ⟨b,cb,bw,_,_,_,high⟩ := another_capture j.gridline cap cap' lt link
  exact not_below g high (S.low b ⟨before.trans cb.le,bw⟩)

/-- **The five rows of a ripe germ**, at the dates from 2700 X before. -/
theorem germ_band {p : Design} {d : ℝ} {j : Stage p d} (sites : ∀ l : ℤ, -2*(j.s.Q:ℤ) ≤ l → l < 3*j.s.Q → Site j (pt j z l) a N) (hN : h ≤ N)
    (k0 : 0 ≤ k) (kQ : k < j.s.Q) (rp : ripeAt j z k (date a h)) (sd : seedAt j (pt j z k) (date a h))
    (mh : m+2700*(j.s.Q*highN j.s) ≤ h) (close : h ≤ m+1300000000000*(j.s.Q*highN j.s)) {l : ℤ} (l0 : -2*(j.s.Q:ℤ) ≤ l) (lQ : l < 3*j.s.Q) :
    seedAt j (pt j z l) (date a m) ∧ rawAt j (pt j z l) (date a m) = l := by
  have ad : rawAt j (pt j z k) (date a h) = k := by
    have g := rp.2.2 sd
    have e := rp.1.2
    rwa [Int.emod_eq_of_lt g.1 g.2] at e
  have e (q : ℕ) : date (a+m) q = date a (m+q) := date_shift ..
  have eh : date (a+m) (h-m) = date a h := by rw [e]; congr 1; omega
  have g := germ_line (a := a+m) (N := h-m) (n := h-m) (m := 0) (l := l) (fun l l0 lQ => by
      have S := sites l l0 lQ
      exact ⟨S.fund,by have := S.warm; omega,fun y hy v lo hi => S.tests y hy v
        ((date_le.mpr (Nat.zero_le _)).trans ((show date a (m+0) = date (a+m) 0 from (e 0).symm).le.trans lo))
        (hi.trans (by rw [eh]; exact date_le.mpr hN))⟩)
    (by omega) le_rfl (by rw [eh]; exact sd) (by rw [eh]; exact ad) (by
      have := rp.2.1
      have := (stages j.s).1
      rw [eh]; omega) (by omega) (by omega) (by omega) l0 lQ
  have e0 : date (a+m) 0 = date a m := by rw [e,Nat.add_zero]
  rwa [e0] at g

/-- **Two germs near each other do not ripen at one time.** -/
theorem two_germs {p : Design} {d : ℝ} {j : Stage p d} (sz : ∀ l : ℤ, -2*(j.s.Q:ℤ) ≤ l → l < 3*j.s.Q → Site j (pt j z l) a N)
    (so : ∀ l : ℤ, -2*(j.s.Q:ℤ) ≤ l → l < 3*j.s.Q → Site j (pt j o l) a N) (hN : h ≤ N) (hN' : h' ≤ N)
    (k0 : 0 ≤ k) (kQ : k < j.s.Q) (k0' : 0 ≤ k') (kQ' : k' < j.s.Q) (rp : ripeAt j z k (date a h)) (rp' : ripeAt j o k' (date a h'))
    (sd : seedAt j (pt j z k) (date a h)) (sd' : seedAt j (pt j o k') (date a h'))
    (mh : m+2700*(j.s.Q*highN j.s) ≤ h) (close : h ≤ m+1300000000000*(j.s.Q*highN j.s))
    (mh' : m+2700*(j.s.Q*highN j.s) ≤ h') (close' : h' ≤ m+1300000000000*(j.s.Q*highN j.s))
    (near : |o-z| < 2*((j.s.Q:ℤ)*j.s.B)) : o = z := by
  have b : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have two := (stages j.s).1
  have near := abs_lt.mp near
  obtain ⟨so1,so2⟩ := germ_band so hN' k0' kQ' rp' sd' mh' close' (l := 0) (by omega) (by omega)
  have po : pt j o 0 = o := by unfold pt; ring
  rw [po] at so1 so2
  obtain ⟨l,hl⟩ : ∃ l, l = (o-z)/(j.s.B:ℤ) := ⟨_,rfl⟩
  have d1 := Int.emod_add_mul_ediv (o-z) (j.s.B:ℤ)
  have d2 := Int.emod_nonneg (o-z) b.ne'
  have d3 := Int.emod_lt_of_pos (o-z) b
  rw [← hl] at d1
  generalize (o-z)%(j.s.B:ℤ) = r at d1 d2 d3
  have l0 : -2*(j.s.Q:ℤ) ≤ l := by
    by_contra! q
    have : (j.s.B:ℤ)*l ≤ (j.s.B:ℤ)*(-2*(j.s.Q:ℤ)-1) := mul_le_mul_of_nonneg_left (by omega) b.le
    nlinarith
  have lQ : l < 3*(j.s.Q:ℤ) := by
    by_contra! q
    have : (j.s.B:ℤ)*(3*(j.s.Q:ℤ)) ≤ (j.s.B:ℤ)*l := mul_le_mul_of_nonneg_left q b.le
    nlinarith
  obtain ⟨z1,z2⟩ := germ_band sz hN k0 kQ rp sd mh close l0 lQ
  have g1 : (j.A.F (j.A.h (pt j z l) (date a m))).kind = .germ := z1
  have g2 : (j.A.F (j.A.h o (date a m))).kind = .germ := so1
  have same := live_apart (x := o) (y := pt j z l) (t := date a m) (by rw [g2]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩)
    (by rw [g1]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩) (by
      have : o-pt j z l = r := by unfold pt; linarith
      rw [this,abs_of_nonneg d2]; exact d3)
  rw [← same,so2] at z2
  rw [same,← z2]
  unfold pt
  ring

/-- **What converts near the sender**: a conversion at h carries a word; or the base is bare again at a later date before e; or it lies a lower
period before the capture e of the letter which bids. -/
theorem Dryzone.strays (D : Dryzone j x a N lo) (R4 : ordered j) (R5 : lateSafe j) (K : 4096 ≤ j.s.plan.K)
    (room : Lift21.wideEnough ≤ j.s.plan.R) (wide : 160000000000000000 ≤ j.s.Q)
    (back : lo+2*j.s.high+attribSpan j.s+400*j.s.high ≤ date a r₀) {e : ℕ}
    (sup : ∀ n, e ≤ n → n ≤ N → Doom.supportedAt j o (date a n)) (near : |o-z| < 2*(j.s.next.B:ℤ)) (ne : o ≠ z)
    (l : x-(j.s.next.B:ℤ) ≤ z) (u : z ≤ x+(j.s.next.B:ℤ)) (ol : x-(j.s.next.B:ℤ) ≤ o) (ou : o ≤ x+(j.s.next.B:ℤ))
    {h : ℕ} {k : ℤ} (first : (captures j.r j.h o (date a e) ∧ fromRow j.r j.h o (date a e) ∉ j.U.L.latent) ∨ e+2702*(j.s.Q*highN j.s) ≤ h)
    (eN : e+600*(j.s.Q*highN j.s) ≤ N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (rp : ripeAt j z k (date a h)) (h1 : r₀+convN j+8000*(j.s.Q*highN j.s) ≤ h)
    (h3 : h+600*(j.s.Q*highN j.s) ≤ N) :
    wordAt g j z a h ∨ (∃ r, r+highN j.s ≤ e ∧ (∀ i, r ≤ i → i ≤ r+highN j.s → bare j z (date a i)) ∧
        ∀ N₂ ≤ N, (∀ i, h < i → i+600*(j.s.Q*highN j.s) ≤ N₂ → ¬hot j z a i) → ∀ i, r ≤ i → i+600*(j.s.Q*highN j.s) ≤ N₂ → ¬hot j z a i) ∨
      h+lowN j.s.next ≤ e+3300*(j.s.Q*highN j.s) := by

  have B := wide_body j
  have two := (stages j.s).1
  have H := highN_pos j
  have HX : 210*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ two
  have own := sentinel_of sup
  have ln : 5000*(j.s.Q*highN j.s) ≤ lowN j.s.next := by
    have := Nat.mul_le_mul_left (highN j.s) (period_size D.fund K).1
    have e1 : highN j.s*(200000000000000*j.s.Q) = 200000000000000*(j.s.Q*highN j.s) := by ring
    have e2 : highN j.s*(132*j.s.U+j.s.plan.R*j.s.Q) = 132*(highN j.s*j.s.U)+highN j.s*(j.s.plan.R*j.s.Q) := by ring
    have hn := high_next j
    have ra := ratio j.s.next
    omega
  have C := D.clean (z := z) (by linarith [B.1]) (by linarith [B.1])
  have Co := D.clean (z := o) (by linarith [B.1]) (by linarith [B.1])
  have A₀ := D.arms (z := z) (by linarith [B.1]) (by linarith [B.1])
  have bz := D.bodies (z := z) (by linarith [B.1]) (by linarith [B.1])
  have bo := D.bodies (z := o) (by linarith [B.1]) (by linarith [B.1])
  have cl : j.clearBand z lo (splitEnd j.s (date a N)) := D.band (by linarith [B.1]) (by linarith [B.1])
  have co : j.clearBand o lo (splitEnd j.s (date a N)) := D.band (by linarith [B.1]) (by linarith [B.1])
  have l' : lo+56000001*j.s.high ≤ date a 0 := by
    refine le_trans ?_ D.start
    gcongr
    norm_num
  have near' : |o-z| < 2*((j.s.Q:ℤ)*j.s.B) := by rwa [← B.2.2]
  have cv : convN j = bareN j+1000*(j.s.Q*highN j.s) := rfl
  have word {y : ℤ} (y0 : x-(j.s.next.B:ℤ) ≤ y) (y1 : y ≤ x+(j.s.next.B:ℤ)) {h : ℕ} {k : ℤ} (k0 : 0 ≤ k) (kQ : k < j.s.Q)
      (rp : ripeAt j y k (date a h)) (ng : ¬seedAt j (pt j y k) (date a h)) (h1 : r₀+convN j ≤ h) (h2 : h+600*(j.s.Q*highN j.s) ≤ N) :
      wordAt g j y a h := by
    have F := D.flanked (g := g) R4 R5 (r₀ := r₀) (by omega) back (z := y) (by linarith [B.1]) (by linarith [B.1])
    have Cy := D.clean (z := y) (by linarith [B.1]) (by linarith [B.1])
    obtain ⟨h',rfl⟩ : ∃ h', h = r₀+h' := ⟨h-r₀,by omega⟩
    have e : date (a+r₀) h' = date a (r₀+h') := date_shift ..
    exact (F.word g (Cy.part (n := N-r₀) (by omega)) K wide (by omega) (by omega) k0 kQ (by rw [e]; exact rp.1) (by rw [e]; exact rp.2.1) (by rw [e]; exact ng)).unshift
  by_cases sd : seedAt j (pt j z k) (date a h)
  swap
  · exact .inl (word l u k0 kQ rp sd (by omega) h3)
  right
  -- a germ: the capture of the sender is not long before h
  have he : h < e+2702*(j.s.Q*highN j.s) := by
    by_contra! x
    obtain ⟨m,i,c,m1,m2⟩ := own h x (by omega)
    exact no_germ bz (by omega) k0 kQ rp near' c m1 m2 sd
  rcases first with ⟨cap,awake⟩|close
  swap
  · omega
  -- the base of the sender was bare
  obtain ⟨r,hr⟩ : ∃ r, h = r+highN j.s+2700*(j.s.Q*highN j.s) := ⟨h-highN j.s-2700*(j.s.Q*highN j.s),by omega⟩
  have none : ∀ i ≤ highN j.s, bare j o (date a (r+i)) := fun i iH k' c =>
    no_germ bz (by omega) k0 kQ rp near' c (by omega) (by omega) sd
  have own₀ : claim j o 0 (date a e) := (whole_of_cohort (j := j) (z := o) (a := a) (n := e) cap.1.2.2).claims le_rfl (by omega)
  have re : r+highN j.s < e := by
    by_contra! x
    exact no_germ bz (by omega) k0 kQ rp near' own₀ (by omega) (by omega) sd
  have er (i : ℕ) : date (a+r) i = date a (r+i) := date_shift ..
  obtain ⟨h',h1',h2',k',k0',kQ',rp'⟩ : ∃ h', r ≤ h' ∧ h' ≤ e ∧ ∃ k' : ℤ, 0 ≤ k' ∧ k' < j.s.Q ∧ ripeAt j o k' (date a h') := by
    by_contra! no
    have P : Clean j o (a+r) (e-r) := Co.part (by omega)
    have := P.rowsites.bare_ripe (fun i iN k k0 kQ rp => by
      rw [er] at rp
      exact no (r+i) (by omega) (by omega) k k0 kQ rp) (fun i iH => by rw [er]; exact none i iH) (e-r) le_rfl
    rw [er,show r+(e-r) = e by omega] at this
    exact this 0 own₀
  by_cases sd' : seedAt j (pt j o k') (date a h')
  · -- two germs: they are far apart, and the second one held the place of z
    left
    have far : h+2701*(j.s.Q*highN j.s)+highN j.s ≤ h' := by
      by_contra! x
      exact ne (two_germs (m := r-3000*(j.s.Q*highN j.s)) bz bo (by omega) (by omega) k0 kQ k0' kQ' rp rp' sd sd' (by omega) (by omega) (by omega) (by omega) near')
    refine ⟨h'-2700*(j.s.Q*highN j.s)-highN j.s,by omega,fun i i1 i2 k c => ?_,fun N₂ _ cold i i1 i2 => cold i (by omega) i2⟩
    exact no_germ bo (by omega) k0' kQ' rp' (by rw [abs_sub_comm]; exact near') c (by omega) (by omega) sd'
  -- an arm: the first letter of the sender is dormant
  right
  obtain ⟨c,c1,c2,cap',new⟩ := word ol ou k0' kQ' rp' sd' (by omega) (by omega)
  have low : date a (h'-533*(j.s.Q*highN j.s)) ≤ c := by
    refine le_of_add_le_add_right (a := ((533*(j.s.Q*highN j.s):ℕ):Time)) (le_trans (le_of_eq ?_) c1)
    rw [← date_add]; congr 1; omega
  have early (n : ℕ) (h : 3*highN j.s ≤ n) : 3*j.s.high ≤ date a n := by
    rw [← high_cast]; unfold date; exact_mod_cast (show 3*highN j.s ≤ a+n by omega)
  have top (n : ℕ) (h : n ≤ N) : date a n ≤ splitEnd j.s (date a N) := (date_le.mpr h).trans (FinishSpan.end_later j.s _)
  have lt : date a (e+600*(j.s.Q*highN j.s)) < date a e+j.s.next.low := by
    have ra := ratio j.s.next
    rw [← low_cast,← date_add]
    exact date_lt.mpr (by omega)
  rcases lt_trichotomy c (date a e) with q|q|q
  · have := capture_alone room cap' cap q ((early _ (by omega)).trans low) (clearBand_mono co le_rfl (top _ (by omega)))
      (l'.trans ((date_le.mpr (Nat.zero_le _)).trans low))
    have g1 : date a (h'-533*(j.s.Q*highN j.s))+j.s.next.low ≤ date a e := (add_le_add_left low _).trans this
    rw [← low_cast,← date_add] at g1
    have := date_le.mp g1
    omega
  · exact (awake (q ▸ new.2)).elim
  · have := capture_alone room cap cap' q (early _ (by omega)) (clearBand_mono co le_rfl (c2.trans (top _ (by omega))))
      (l'.trans (date_le.mpr (Nat.zero_le _)))
    exact absurd (this.trans (c2.trans (date_le.mpr (by omega)))) (not_le.mpr lt)

/-- **Every untouched base near the sender is bare soon after M**, whatever converted before the capture c of the letter which bids. The
date M is at most one lower period and a correction after c. -/
theorem Dryzone.calmed (D : Dryzone j x a N lo) (R4 : ordered j) (R5 : lateSafe j) (LO : openLoose j) (K : 4096 ≤ j.s.plan.K)
    (room : Lift21.wideEnough ≤ j.s.plan.R)
    (wide : 160000000000000000 ≤ j.s.Q) (big : 200000000000000*j.s.Q ≤ j.s.U) (rh : ripeN j ≤ highN j.s.next)
    (back : lo+2*j.s.high+attribSpan j.s+400*j.s.high ≤ date a r₀)
    (init : j.startBirth) (G : guarded j.r j.h x A true) (from₀ : A ≤ date a M) (to₀ : splitEnd j.s (date a N) ≤ A+2*j.s.next.high) (MN : M ≤ N)
    {e : ℕ} (first : (captures j.r j.h o (date a e) ∧ fromRow j.r j.h o (date a e) ∉ j.U.L.latent ∧
      e+swiftN j+10000*(j.s.Q*highN j.s) ≤ M+lowN j.s.next) ∨ e+swiftN j+10000*(j.s.Q*highN j.s) ≤ M)
    (sup : ∀ n, e ≤ n → n ≤ N → Doom.supportedAt j o (date a n)) (near : |o-z| < 2*(j.s.next.B:ℤ)) (ne : o ≠ z)
    (l : x-(j.s.next.B:ℤ) ≤ z) (u : z ≤ x+(j.s.next.B:ℤ)) (ol : x-(j.s.next.B:ℤ) ≤ o) (ou : o ≤ x+(j.s.next.B:ℤ))
    (eM : e+10000*(j.s.Q*highN j.s) ≤ M)
    (late : r₀+convN j+swiftN j+10000*(j.s.Q*highN j.s) ≤ M)
    (alt : openN j+ripeN j+5000*(j.s.Q*highN j.s)+1 ≤ M ∨ (∀ i ≤ 3*highN j.s, bare j z (date a i)) ∨ ∃ B, Banking j z a B ∧ bankN j B ≤ M)
    (un : ∀ t, date a M ≤ t → t ≤ A+2*j.s.next.high → ¬standing j.r j.h z t) :
    ∀ n, M+fallN j ≤ n → n+warmup j+600*(j.s.Q*highN j.s) ≤ N → bare j z (date a n) := by
  have B := wide_body j
  have two := (stages j.s).1
  have H := highN_pos j
  have HX : 210*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ two
  have own := sentinel_of sup
  have rl : 5000000000000*(j.s.Q*highN j.s) ≤ ripeN j := by
    have := Nat.mul_le_mul_right (highN j.s) big
    have e1 : 200000000000000*j.s.Q*highN j.s = 200000000000000*(j.s.Q*highN j.s) := by ring
    rw [e1] at this
    have : 5000000000000*(j.s.Q*highN j.s) ≤ (j.s.U-j.s.Q)*highN j.s := by rw [Nat.sub_mul]; omega
    refine this.trans ?_
    unfold ripeN
    refine le_trans (Nat.mul_le_mul_right _ ?_) le_add_self
    omega
  have C := D.clean (z := z) (by linarith [B.1]) (by linarith [B.1])
  have Co := D.clean (z := o) (by linarith [B.1]) (by linarith [B.1])
  have A₀ := D.arms (z := z) (by linarith [B.1]) (by linarith [B.1])
  have bz := D.bodies (z := z) (by linarith [B.1]) (by linarith [B.1])
  have bo := D.bodies (z := o) (by linarith [B.1]) (by linarith [B.1])
  have cl : j.clearBand z lo (splitEnd j.s (date a N)) := D.band (by linarith [B.1]) (by linarith [B.1])
  have co : j.clearBand o lo (splitEnd j.s (date a N)) := D.band (by linarith [B.1]) (by linarith [B.1])
  have l' : lo+56000001*j.s.high ≤ date a 0 := by
    refine le_trans ?_ D.start
    gcongr
    norm_num
  have near' : |o-z| < 2*((j.s.Q:ℤ)*j.s.B) := by rwa [← B.2.2]
  have cv : convN j = bareN j+1000*(j.s.Q*highN j.s) := rfl
  have word {y : ℤ} (y0 : x-(j.s.next.B:ℤ) ≤ y) (y1 : y ≤ x+(j.s.next.B:ℤ)) {h : ℕ} {k : ℤ} (k0 : 0 ≤ k) (kQ : k < j.s.Q)
      (rp : ripeAt j y k (date a h)) (ng : ¬seedAt j (pt j y k) (date a h)) (h1 : r₀+convN j ≤ h) (h2 : h+600*(j.s.Q*highN j.s) ≤ N) :
      wordAt g j y a h := by
    have F := D.flanked (g := g) R4 R5 (r₀ := r₀) (by omega) back (z := y) (by linarith [B.1]) (by linarith [B.1])
    have Cy := D.clean (z := y) (by linarith [B.1]) (by linarith [B.1])
    obtain ⟨h',rfl⟩ : ∃ h', h = r₀+h' := ⟨h-r₀,by omega⟩
    have e : date (a+r₀) h' = date a (r₀+h') := date_shift ..
    exact (F.word g (Cy.part (n := N-r₀) (by omega)) K wide (by omega) (by omega) k0 kQ (by rw [e]; exact rp.1) (by rw [e]; exact rp.2.1) (by rw [e]; exact ng)).unshift
  refine C.gone_soon g (M := M) A₀ K LO wide big cl l' rh
    (fun h k k0 kQ rp h1 h2 h3 => ?_) (by omega) alt MN
    (fun t t1 t2 => visible init G (by linarith [B.1]) (by linarith [B.1]) (from₀.trans t1) (t2.trans to₀))
    (fun t t1 t2 => un t t1 (t2.trans to₀))
  rcases D.strays R4 R5 K room wide back sup near ne l u ol ou (first.imp (fun h => ⟨h.1,h.2.1⟩) fun q => by omega) (by omega) k0 kQ rp (by omega) h3 with w|⟨r,r1,r2,r3⟩|far
  · exact .inl w
  · exact .inr ⟨r,by omega,r2,r3⟩
  · exfalso
    rcases first with ⟨_,_,close⟩|close <;> omega

end
end Gacs.Paper.SteadyBirth
