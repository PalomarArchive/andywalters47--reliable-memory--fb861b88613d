module

public import Bind22.EarlyFeedC

/-! `late` for a band at the left end of the row, in the mirrored coordinates of `wall_left`, and the quiet stretch at
either end with `late` supplied. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n N : ℕ} {a b c g o s t u v w x z E T F : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}

theorem lost_band_left {y : ℤ} {t w : ℝ} (h : e.CentreLost r v T g (-y) t w) : 1-(r.R:ℤ) ≤ y ∧ y < 1-(r.L:ℤ) := by
  have := lost_band h
  omega

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v)) (Td : T ≤ dusk55 j v)
  (clean : j.Swept e.y r (eve_w j v) T)
  (calm : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ T → ∀ h : e.Refill v k a t w, h.unforged)
  (gd : dawn j v+j.s.high ≤ g)
  (old : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
    PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.centreOrder k t)
  (gs : g+133*j.s.high ≤ s)

include q Td gd old gs in
/-- A pitch of a band that stood from dawn to s, empty at x, is a mark used by x. -/
theorem Urgent.bare_marked_left (start : ∀ k, r.L ≤ k → k < r.R → ∀ u ∈ Set.Icc (dawn j v) s,
      member j.A (Seventeen.baseAt j.A e.y k) u) (sx : s ≤ x) (xT : x ≤ T) (lk : r.L ≤ k) (kr : k < r.R)
    (gone : ¬member j.A (Seventeen.baseAt j.A e.y k) x) :
    -(k:ℤ) ∈ Front.marks (1-(r.R:ℤ)) (1-(r.L:ℤ)) (s:ℝ) (fun m => e.WMem_w (-m)) (fun n => e.CentreLost r v T g (-n)) ∧
      Front.markDate (s:ℝ) (fun m => e.WMem_w (-m)) (fun n => e.CentreLost r v T g (-n)) (-(k:ℤ)) ≤ x := by
  have ds : dawn j v ≤ s := le_self_add.trans (gd.trans (le_self_add.trans gs))
  have on : k < j.s.Q := kr.trans_le r.inside
  obtain ⟨o,so,ox,sw,lost,hist⟩ := firstExit (x:=Seventeen.baseAt j.A e.y k)
    (P:=fun q => (j.A.F q).kind = .member) j.ground.regular.right j.ground.regular.finite sx
    (start k lk kr s ⟨ds,le_rfl⟩) gone
  have orig : e.original v k o := ⟨ds.trans_lt so,sw,lost,fun u hu => by
    rcases le_total u s with le|ge
    · exact start k lk kr u ⟨hu.1,le⟩
    exact hist u ge hu.2⟩
  have gw : g < o := lt_of_le_of_lt (le_self_add.trans gs) so
  obtain ⟨t,h⟩ := q.lost_original_w Td gd old lk kr gw (ox.trans xT) orig
  have first : Front.FirstAt (s:ℝ) (fun m => e.WMem_w (-m)) (fun n => e.CentreLost r v T g (-n)) (-(k:ℤ)) (o:ℝ) :=
    ⟨⟨(t:ℝ),k,t,o,neg_neg _,rfl,rfl,h,gw⟩,real_lt.mp so,fun u su uo => by
      obtain ⟨u,rfl⟩ := real_date su
      show e.WMem_w (- -(k:ℤ)) u
      rw [neg_neg]
      exact (wmem_iff_w on).mpr (hist u (real_le.mpr su) (real_lt.mpr uo))⟩
  obtain ⟨mem,eq⟩ := Front.FirstAt.mark (M:=fun m => e.WMem_w (-m)) (D₀:=fun n => e.CentreLost r v T g (-n)) (L:=1-(r.R:ℤ))
    (R:=1-(r.L:ℤ)) (fun h => lost_band_left h) (fun h => lost_gone h) first
  exact ⟨mem,by rw [eq]; exact real_le.mp ox⟩

include q Td gd old gs in
/-- The empty pitches at x are at most the marks used by x. -/
theorem Urgent.bare_count_left (start : ∀ k, r.L ≤ k → k < r.R → ∀ u ∈ Set.Icc (dawn j v) s,
      member j.A (Seventeen.baseAt j.A e.y k) u) (sx : s ≤ x) (xT : x ≤ T)
    (count : (Front.marks (1-(r.R:ℤ)) (1-(r.L:ℤ)) (s:ℝ) (fun m => e.WMem_w (-m)) (fun n => e.CentreLost r v T g (-n))).card ≤ N) :
    (e.bare r x).card ≤ N-((Front.marks (1-(r.R:ℤ)) (1-(r.L:ℤ)) (s:ℝ) (fun m => e.WMem_w (-m)) (fun n => e.CentreLost r v T g (-n))).filter
      ((x:ℝ) < Front.markDate (s:ℝ) (fun m => e.WMem_w (-m)) (fun n => e.CentreLost r v T g (-n)) ·)).card := by
  have inj : (e.bare r x).card ≤ ((Front.marks (1-(r.R:ℤ)) (1-(r.L:ℤ)) (s:ℝ) (fun m => e.WMem_w (-m)) (fun n => e.CentreLost r v T g (-n))).filter
      (fun y => ¬((x:ℝ) < Front.markDate (s:ℝ) (fun m => e.WMem_w (-m)) (fun n => e.CentreLost r v T g (-n)) y))).card := by
    refine Finset.card_le_card_of_injOn (fun k : ℕ => -(k:ℤ)) ?_ (fun a _ b _ h => Int.ofNat.inj (neg_inj.mp h))
    intro k hk
    have hk' : k ∈ e.bare r x := hk
    obtain ⟨hb,gone⟩ := Finset.mem_filter.mp hk'
    obtain ⟨lk,kr⟩ := Finset.mem_Ico.mp hb
    obtain ⟨mem,le⟩ := q.bare_marked_left Td gd old gs start sx xT lk kr gone
    exact Finset.mem_filter.mpr ⟨mem,not_lt.mpr le⟩
  have split := Finset.card_filter_add_card_filter_not
    (s:=Front.marks (1-(r.R:ℤ)) (1-(r.L:ℤ)) (s:ℝ) (fun m => e.WMem_w (-m)) (fun n => e.CentreLost r v T g (-n)))
    (fun y => (x:ℝ) < Front.markDate (s:ℝ) (fun m => e.WMem_w (-m)) (fun n => e.CentreLost r v T g (-n)) y)
  omega

include q f init big clear seen Td clean calm gd old gs in
/-- `late` of `feed_left`. The band stands from dawn to s (`start`); `dry`, `rim` and `tip` are the inputs of
`brim_worn_sharp` and its "armed" case at the start of the row. -/
theorem Urgent.feed_late_left (hL : r.L = 0) (size : r.R ≤ r.L+42) (roomR : r.R+22 ≤ j.s.Q) (FT : F ≤ T)
    (start : ∀ k, r.L ≤ k → k < r.R → ∀ u ∈ Set.Icc (dawn j v) s, member j.A (Seventeen.baseAt j.A e.y k) u)
    (count : (Front.marks (1-(r.R:ℤ)) (1-(r.L:ℤ)) (s:ℝ) (fun m => e.WMem_w (-m)) (fun n => e.CentreLost r v T g (-n))).card ≤ N)
    (dry : e.settledDry r s F) (rim : ¬j.RimLate e.y s F)
    (tip : ∀ t ∈ Set.Icc s F, ¬j.contact (Seventeen.baseAt j.A e.y 0) false t) :
    ∀ Z x w : ℝ, (s:ℝ) ≤ x → x+22700*j.s.high < Z → e.lostDate r v T g w → x < w → w ≤ F →
      (∀ w', e.lostDate r v T g w' → x < w' → w ≤ w') →
      x+(Front.seat N ((Front.marks (1-(r.R:ℤ)) (1-(r.L:ℤ)) (s:ℝ) (fun m => e.WMem_w (-m)) (fun n => e.CentreLost r v T g (-n))).filter
        (x < Front.markDate (s:ℝ) (fun m => e.WMem_w (-m)) (fun n => e.CentreLost r v T g (-n)) ·)).card:ℝ)*j.s.high < w → e.wornReal r v w := by
  intro Z x w sx _ lw xw wF min₀ slow
  obtain ⟨o,rfl,k,t,h,gw⟩ := lw
  obtain ⟨x,rfl⟩ := real_date sx
  have sx' : s ≤ x := real_le.mpr sx
  have xo : x < o := real_lt.mpr xw
  have oF : o ≤ F := real_le.mpr wF
  have oT : o ≤ T := oF.trans FT
  have hw : o ≤ v+60000000*j.s.high := oT.trans (Td.trans (dusk_room55 j v))
  have lk := h.lo
  have kr := h.hi
  have ds : dawn j v ≤ s := le_self_add.trans (gd.trans (le_self_add.trans gs))
  have gx : g ≤ x := (le_self_add.trans gs).trans sx'
  have bad : e.falls k x o := ⟨h.switch,h.gone,max t x,le_max_right _ _,max_lt h.act.before xo,fun u hu => by
    have same : j.A.h (Seventeen.baseAt j.A e.y k) u = j.A.h (Seventeen.baseAt j.A e.y k) t :=
      h.act.held u ((le_max_left _ _).trans hu.1) hu.2
    unfold member
    rw [same]
    exact h.live⟩
  have least : ∀ n z, r.L ≤ n → n < r.R → e.falls n x z → o ≤ z := by
    intro n z ln nr fz
    by_contra! zo
    have xz : x < z := by
      obtain ⟨-,-,c',xc,cz,-⟩ := fz
      exact xc.trans_lt cz
    have lz := q.lost_of_falls_w f init big Td calm gd old ln nr (lt_of_le_of_lt gx xz) (zo.le.trans oT)
      (fz.back (ds.trans sx'))
    exact absurd (real_le.mpr (min₀ _ lz (real_lt.mp xz))) (not_le.mpr zo)
  have few := q.bare_count_left (N:=N) Td gd old gs start sx' (xo.le.trans oT) count
  obtain ⟨n₀,hn⟩ : ∃ n₀, n₀ = ((Front.marks (1-(r.R:ℤ)) (1-(r.L:ℤ)) (s:ℝ) (fun m => e.WMem_w (-m)) (fun n => e.CentreLost r v T g (-n))).filter
      ((x:ℝ) < Front.markDate (s:ℝ) (fun m => e.WMem_w (-m)) (fun n => e.CentreLost r v T g (-n)) ·)).card := ⟨_,rfl⟩
  rw [←hn] at slow few
  obtain ⟨M,hM⟩ : ∃ M, M = N-n₀ := ⟨_,rfl⟩
  rw [←hM] at few
  have long : pace j x M+4001*j.s.high ≤ o := by
    apply real_le.mpr
    have e₁ : (Front.seat N n₀:ℝ) = 2600*(M:ℝ)+4001 := by
      unfold Front.seat
      rw [←hM]
      push_cast
      ring
    rw [e₁] at slow
    unfold pace
    push_cast
    linarith
  have shape : e.Brim r := ⟨.inl (by omega),clear⟩
  have out : e.heldFlanks r c o := fun n fl z y => seen n fl z ⟨y.1,y.2.trans (oT.trans Td)⟩
  rcases q.brim_worn_full f init big shape hw out ((dawn_late j v).trans (ds.trans sx')) few lk kr bad least
      (fun c' b' xc bo => dry c' b' (sx'.trans xc) (bo.trans oF)) long
      (clean.shorter ((eve_dawn_w j v).trans (ds.trans sx')) oT) (fun h => rim (h.wider sx' oF)) with full|arm
  · exact ⟨o,rfl,full⟩
  exfalso
  rcases arm with ⟨-,t',ht,meet⟩|⟨k20,-⟩
  swap
  · omega
  exact tip t' ⟨sx'.trans ht.1,ht.2.trans oF⟩ meet

include q f init big clear seen Td clean calm gd old gs in
/-- The quiet stretch of a band at the right end of the row, with `late` supplied. Input `start` (the band stands from
dawn to s), `count` and `N19` (at most N ≤ 19 pitches ever have a first loss), `dry`, `rim`, `tip`, `fast`, `room`. -/
theorem Urgent.quiet_right {Far : ℕ} (lends : j.Lends) (ET : E+40*j.s.high ≤ T) (hR : r.R = j.s.Q) (LR : r.L < r.R)
    (size : r.R ≤ r.L+42) (roomL : 22 ≤ r.L)
    (ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w)
    (FE : F+18000*j.s.high ≤ E) (span : F ≤ s+3050000*j.s.high)
    (start : ∀ k, r.L ≤ k → k < r.R → ∀ u ∈ Set.Icc (dawn j v) s, member j.A (Seventeen.baseAt j.A e.y k) u)
    (count : (Front.marks (r.L:ℤ) (r.R:ℤ) (s:ℝ) e.WMem_w (e.CentreLost r v T g)).card ≤ N) (N19 : N ≤ 19)
    (dry : e.settledDry r s F) (rim : ¬j.RimLate e.y s F)
    (tip : ∀ t ∈ Set.Icc s F, ¬j.contact (Seventeen.baseAt j.A e.y (j.s.Q-1)) true t)
    (fast : ∀ Z : ℝ, (∀ {n t w}, e.CentreLost r v T g n t w → w+18000*j.s.high ≤ E →
        (∀ u, (s:ℝ) ≤ u → u < w → e.WMem_w n u) ∨
        (∃ m t' w', e.CentreLost r v T g m t' w' ∧ Front.Paid (s:ℝ) e.WMem_w e.Heft m w' ∧ w' ≤ w+11300*j.s.high ∧
          w ≤ w'+22900*j.s.high) ∨ (w ≤ Z+29000*j.s.high ∧ Z ≤ w+22700*j.s.high)) →
      ∀ x w : ℝ, (s:ℝ) ≤ x → Z+29000*j.s.high ≤ x → e.lostDate r v T g w → x < w → w ≤ F →
      (∀ w', e.lostDate r v T g w' → x < w' → w ≤ w') →
      w ≤ x+(Front.refit N Far ((Front.marks (r.L:ℤ) (r.R:ℤ) (s:ℝ) e.WMem_w (e.CentreLost r v T g)).filter
        (x < Front.markDate (s:ℝ) e.WMem_w (e.CentreLost r v T g) ·)).card:ℝ)*j.s.high)
    (room : (s:ℝ)+(Front.due N Far N 0:ℝ)*j.s.high ≤ F) :
    ∃ x : ℝ, (s:ℝ) ≤ x ∧ x+276100*j.s.high ≤ F ∧ ∀ w, e.lostDate r v T g w → x < w → x+276100*j.s.high < w :=
  q.feed_right f init big clear seen Td clean calm gd old lends gs ET hR LR size roomL ties FE span count N19
    (q.feed_late_right f init big clear seen Td clean calm gd old gs hR size roomL
      ((le_self_add.trans FE).trans (le_self_add.trans ET)) start count dry rim tip) fast room

include q f init big clear seen Td clean calm gd old gs in
/-- The quiet stretch of a band at the left end of the row, with `late` supplied. Input `start` (the band stands from
dawn to s), `count` and `N19` (at most N ≤ 19 pitches ever have a first loss), `dry`, `rim`, `tip`, `fast`, `room`. -/
theorem Urgent.quiet_left {Far : ℕ} (lends : j.Lends) (ET : E+40*j.s.high ≤ T) (hL : r.L = 0) (LR : r.L < r.R)
    (size : r.R ≤ r.L+42) (roomR : r.R+22 ≤ j.s.Q)
    (ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w)
    (FE : F+18000*j.s.high ≤ E) (span : F ≤ s+3050000*j.s.high)
    (start : ∀ k, r.L ≤ k → k < r.R → ∀ u ∈ Set.Icc (dawn j v) s, member j.A (Seventeen.baseAt j.A e.y k) u)
    (count : (Front.marks (1-(r.R:ℤ)) (1-(r.L:ℤ)) (s:ℝ) (fun m => e.WMem_w (-m)) (fun n => e.CentreLost r v T g (-n))).card ≤ N) (N19 : N ≤ 19)
    (dry : e.settledDry r s F) (rim : ¬j.RimLate e.y s F)
    (tip : ∀ t ∈ Set.Icc s F, ¬j.contact (Seventeen.baseAt j.A e.y 0) false t)
    (fast : ∀ Z : ℝ, (∀ {n t w}, e.CentreLost r v T g (-n) t w → w+18000*j.s.high ≤ E →
        (∀ u, (s:ℝ) ≤ u → u < w → e.WMem_w (-n) u) ∨
        (∃ m t' w', e.CentreLost r v T g (-m) t' w' ∧ Front.Paid (s:ℝ) (fun m => e.WMem_w (-m)) (fun m => e.Heft (-m)) m w' ∧ w' ≤ w+11300*j.s.high ∧
          w ≤ w'+22900*j.s.high) ∨ (w ≤ Z+29000*j.s.high ∧ Z ≤ w+22700*j.s.high)) →
      ∀ x w : ℝ, (s:ℝ) ≤ x → Z+29000*j.s.high ≤ x → e.lostDate r v T g w → x < w → w ≤ F →
      (∀ w', e.lostDate r v T g w' → x < w' → w ≤ w') →
      w ≤ x+(Front.refit N Far ((Front.marks (1-(r.R:ℤ)) (1-(r.L:ℤ)) (s:ℝ) (fun m => e.WMem_w (-m)) (fun n => e.CentreLost r v T g (-n))).filter
        (x < Front.markDate (s:ℝ) (fun m => e.WMem_w (-m)) (fun n => e.CentreLost r v T g (-n)) ·)).card:ℝ)*j.s.high)
    (room : (s:ℝ)+(Front.due N Far N 0:ℝ)*j.s.high ≤ F) :
    ∃ x : ℝ, (s:ℝ) ≤ x ∧ x+276100*j.s.high ≤ F ∧ ∀ w, e.lostDate r v T g w → x < w → x+276100*j.s.high < w :=
  q.feed_left f init big clear seen Td clean calm gd old lends gs ET hL LR size roomR ties FE span count N19
    (q.feed_late_left f init big clear seen Td clean calm gd old gs hL size roomR
      ((le_self_add.trans FE).trans (le_self_add.trans ET)) start count dry rim tip) fast room
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
