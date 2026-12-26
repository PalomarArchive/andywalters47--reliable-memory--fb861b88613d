module

public import Bind22.EarlyFeedB
public import Bind22.FeedFill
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

/-! `late` of `Front.quiet_before` for a band at the right end of the row, from `brim_worn_sharp`. The band stands from
dawn to the start s; then a pitch that is empty at x has had its first loss by x, so the empty pitches are counted by the
marks that are used. -/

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

theorem lost_band {y : ℤ} {t w : ℝ} (h : e.CentreLost r v T g y t w) : (r.L:ℤ) ≤ y ∧ y < (r.R:ℤ) := by
  obtain ⟨k,t,w,rfl,rfl,rfl,h,-⟩ := h
  exact ⟨by exact_mod_cast h.lo,by exact_mod_cast h.hi⟩

theorem lost_gone {y : ℤ} {t w : ℝ} (h : e.CentreLost r v T g y t w) : ¬e.WMem_w y w := by
  obtain ⟨k,t,w,rfl,rfl,rfl,h,-⟩ := h
  exact fun mem => h.gone ((wmem_iff_w (h.hi.trans_le r.inside)).mp mem)

/-- `brim_worn_sharp` with the full row before the worn loss kept. -/
theorem Urgent.brim_worn_full {M : ℕ} (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (shape : e.Brim r) (last : w ≤ v+60000000*j.s.high)
    (out : e.heldFlanks r a w) (base : v+51190*j.s.high ≤ s) (few : (e.bare r s).card ≤ M)
    (lk : r.L ≤ k) (kr : k < r.R) (bad : e.falls k s w)
    (least : ∀ n z, r.L ≤ n → n < r.R → e.falls n s z → w ≤ z)
    (dry : e.settledDry r s w) (long : pace j s M+4001*j.s.high ≤ w)
    (swept : j.Swept e.y r s w) (rim : ¬j.RimLate e.y s w) : e.wornFull r v w ∨ e.armed s w k := by
  rcases q.brim_worn_sharp f init big shape last out base few lk kr bad least dry long swept rim with
    ⟨g',c',b',worn,dryc⟩|arm
  swap
  · exact .inr arm
  left
  have h₁ : pace j s M+4001*j.s.high < c'+1401*j.s.high :=
    calc pace j s M+4001*j.s.high ≤ w := long
      _ < b'+j.s.high := worn.short
      _ = c'+1401*j.s.high := by rw [←worn.long]; ring
  have h₂ : pace j s M+1401*j.s.high ≤ pace j s M+4001*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have pc : pace j s M ≤ c' := (lt_of_add_lt_add_right (h₂.trans_lt h₁)).le
  have cb : c' ≤ b' := worn.long ▸ le_self_add
  have bw := worn.read
  have none (n : ℕ) (ln : r.L ≤ n) (nr : n < r.R) : ¬fell j e.y n s b' := by
    rintro ⟨z,hz,h⟩
    exact absurd (least n z ln nr h) (not_le.mpr (hz.2.trans_lt bw))
  have whole := q.brim_full_sharp f init big shape (bw.le.trans last)
    (fun n o z y => out n o z ⟨y.1,y.2.trans bw.le⟩) base few (pc.trans cb) none
    (swept.shorter le_rfl bw.le) (fun h => rim (h.wider le_rfl bw.le))
  have sp : s ≤ pace j s M := le_self_add
  have far : s+2000*j.s.high ≤ w :=
    (add_le_add sp (mul_le_mul_of_nonneg_right (by norm_num) zero_le)).trans long
  exact ⟨s,g',c',b',k,⟨base,far,worn,bad,least,fun z hz n ln nr bad => dryc z hz n ln nr ⟨bad.1.1,bad.1.2,.inl bad.2⟩⟩,whole c' ⟨pc,cb⟩⟩

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v)) (Td : T ≤ dusk55 j v)
  (clean : j.Swept e.y r (eve_w j v) T)
  (calm : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ T → ∀ h : e.Refill v k a t w, h.unforged)
  (gd : dawn j v+j.s.high ≤ g)
  (old : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
    PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.centreOrder k t)
  (gs : g+133*j.s.high ≤ s)

include q Td gd old in
/-- The first loss of a pitch that stood since dawn is a loss in the sense of the wall files. -/
theorem Urgent.lost_original_w (lk : r.L ≤ k) (kr : k < r.R) (gw : g < o) (oT : o ≤ T) (orig : e.original v k o) :
    ∃ t, e.CentreLoss r v T k t o := by
  have hw : o ≤ v+60000000*j.s.high := oT.trans (Td.trans (dusk_room55 j v))
  have on : k < j.s.Q := kr.trans_le r.inside
  obtain ⟨dw,sw,gone,all⟩ := orig
  have rows := span_rows (u:=v+45490*j.s.high) q.hit q.room le_self_add hw
  have ps : purged j.A (v+45490*j.s.high) = v+51190*j.s.high := by
    change v+45490*j.s.high+5700*j.s.high = _; ring
  have safe := rows k on
  rw [ps] at safe
  obtain ⟨t,act,mem⟩ := outgoing dw (safe.check (.inl rfl) ((dawn_late j v).trans dw.le) le_rfl) sw all
  have start : dawn j v ≤ t := le_of_add_le_add_right (a:=j.s.high) (gd.trans (gw.le.trans act.short.le))
  exact ⟨t,lk,kr,act,mem,gone,start,oT,old k t o lk kr gw oT ⟨dw,sw,gone,all⟩ act⟩

include q f init big Td calm gd old in
/-- Every loss of a band pitch after g is a loss in the sense of the wall files. -/
theorem Urgent.lost_of_falls_w (lk : r.L ≤ k) (kr : k < r.R) (gw : g < o) (oT : o ≤ T)
    (bad : e.falls k (dawn j v) o) : e.lostDate r v T g (o:ℝ) := by
  by_cases orig : e.original v k o
  · obtain ⟨t,h⟩ := q.lost_original_w Td gd old lk kr gw oT orig
    exact ⟨o,rfl,k,t,h,gw⟩
  obtain ⟨a',t,h⟩ := q.refill_of_fall f init big kr (oT.trans (Td.trans (dusk_room55 j v))) bad orig
  exact ⟨o,rfl,k,t,wall_refill_loss_w calm lk kr oT h,gw⟩

include q Td gd old gs in
/-- A pitch of a band that stood from dawn to s, empty at x, is a mark used by x. -/
theorem Urgent.bare_marked (start : ∀ k, r.L ≤ k → k < r.R → ∀ u ∈ Set.Icc (dawn j v) s,
      member j.A (Seventeen.baseAt j.A e.y k) u) (sx : s ≤ x) (xT : x ≤ T) (lk : r.L ≤ k) (kr : k < r.R)
    (gone : ¬member j.A (Seventeen.baseAt j.A e.y k) x) :
    (k:ℤ) ∈ Front.marks (r.L:ℤ) (r.R:ℤ) (s:ℝ) e.WMem_w (e.CentreLost r v T g) ∧
      Front.markDate (s:ℝ) e.WMem_w (e.CentreLost r v T g) (k:ℤ) ≤ x := by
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
  have first : Front.FirstAt (s:ℝ) e.WMem_w (e.CentreLost r v T g) (k:ℤ) (o:ℝ) :=
    ⟨⟨(t:ℝ),k,t,o,rfl,rfl,rfl,h,gw⟩,real_lt.mp so,fun u su uo => by
      obtain ⟨u,rfl⟩ := real_date su
      exact (wmem_iff_w on).mpr (hist u (real_le.mpr su) (real_lt.mpr uo))⟩
  obtain ⟨mem,eq⟩ := Front.FirstAt.mark (M:=e.WMem_w) (D₀:=e.CentreLost r v T g) (L:=(r.L:ℤ)) (R:=(r.R:ℤ))
    (fun h => lost_band h) (fun h => lost_gone h) first
  exact ⟨mem,by rw [eq]; exact real_le.mp ox⟩

include q Td gd old gs in
/-- The empty pitches at x are at most the marks used by x. -/
theorem Urgent.bare_count (start : ∀ k, r.L ≤ k → k < r.R → ∀ u ∈ Set.Icc (dawn j v) s,
      member j.A (Seventeen.baseAt j.A e.y k) u) (sx : s ≤ x) (xT : x ≤ T)
    (count : (Front.marks (r.L:ℤ) (r.R:ℤ) (s:ℝ) e.WMem_w (e.CentreLost r v T g)).card ≤ N) :
    (e.bare r x).card ≤ N-((Front.marks (r.L:ℤ) (r.R:ℤ) (s:ℝ) e.WMem_w (e.CentreLost r v T g)).filter
      ((x:ℝ) < Front.markDate (s:ℝ) e.WMem_w (e.CentreLost r v T g) ·)).card := by
  have inj : (e.bare r x).card ≤ ((Front.marks (r.L:ℤ) (r.R:ℤ) (s:ℝ) e.WMem_w (e.CentreLost r v T g)).filter
      (fun y => ¬((x:ℝ) < Front.markDate (s:ℝ) e.WMem_w (e.CentreLost r v T g) y))).card := by
    refine Finset.card_le_card_of_injOn (fun k : ℕ => (k:ℤ)) ?_ (fun a _ b _ h => Int.ofNat.inj h)
    intro k hk
    have hk' : k ∈ e.bare r x := hk
    obtain ⟨hb,gone⟩ := Finset.mem_filter.mp hk'
    obtain ⟨lk,kr⟩ := Finset.mem_Ico.mp hb
    obtain ⟨mem,le⟩ := q.bare_marked Td gd old gs start sx xT lk kr gone
    exact Finset.mem_filter.mpr ⟨mem,not_lt.mpr le⟩
  have split := Finset.card_filter_add_card_filter_not
    (s:=Front.marks (r.L:ℤ) (r.R:ℤ) (s:ℝ) e.WMem_w (e.CentreLost r v T g))
    (fun y => (x:ℝ) < Front.markDate (s:ℝ) e.WMem_w (e.CentreLost r v T g) y)
  omega

include q f init big clear seen Td clean calm gd old gs in
/-- `late` of `feed_right`. The band stands from dawn to s (`start`); `dry`, `rim` and `tip` are the inputs of
`brim_worn_sharp` and its "armed" case at the end of the row. -/
theorem Urgent.feed_late_right (hR : r.R = j.s.Q) (size : r.R ≤ r.L+42) (roomL : 22 ≤ r.L) (FT : F ≤ T)
    (start : ∀ k, r.L ≤ k → k < r.R → ∀ u ∈ Set.Icc (dawn j v) s, member j.A (Seventeen.baseAt j.A e.y k) u)
    (count : (Front.marks (r.L:ℤ) (r.R:ℤ) (s:ℝ) e.WMem_w (e.CentreLost r v T g)).card ≤ N)
    (dry : e.settledDry r s F) (rim : ¬j.RimLate e.y s F)
    (tip : ∀ t ∈ Set.Icc s F, ¬j.contact (Seventeen.baseAt j.A e.y (j.s.Q-1)) true t) :
    ∀ Z x w : ℝ, (s:ℝ) ≤ x → x+22700*j.s.high < Z → e.lostDate r v T g w → x < w → w ≤ F →
      (∀ w', e.lostDate r v T g w' → x < w' → w ≤ w') →
      x+(Front.seat N ((Front.marks (r.L:ℤ) (r.R:ℤ) (s:ℝ) e.WMem_w (e.CentreLost r v T g)).filter
        (x < Front.markDate (s:ℝ) e.WMem_w (e.CentreLost r v T g) ·)).card:ℝ)*j.s.high < w → e.wornReal r v w := by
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
  have few := q.bare_count (N:=N) Td gd old gs start sx' (xo.le.trans oT) count
  obtain ⟨n₀,hn⟩ : ∃ n₀, n₀ = ((Front.marks (r.L:ℤ) (r.R:ℤ) (s:ℝ) e.WMem_w (e.CentreLost r v T g)).filter
      ((x:ℝ) < Front.markDate (s:ℝ) e.WMem_w (e.CentreLost r v T g) ·)).card := ⟨_,rfl⟩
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
  have shape : e.Brim r := ⟨.inr (by omega),clear⟩
  have out : e.heldFlanks r c o := fun n fl z y => seen n fl z ⟨y.1,y.2.trans (oT.trans Td)⟩
  rcases q.brim_worn_full f init big shape hw out ((dawn_late j v).trans (ds.trans sx')) few lk kr bad least
      (fun c' b' xc bo => dry c' b' (sx'.trans xc) (bo.trans oF)) long
      (clean.shorter ((eve_dawn_w j v).trans (ds.trans sx')) oT) (fun h => rim (h.wider sx' oF)) with full|arm
  · exact ⟨o,rfl,full⟩
  exfalso
  rcases arm with ⟨k20,-⟩|⟨-,t',ht,meet⟩
  · omega
  exact tip t' ⟨sx'.trans ht.1,ht.2.trans oF⟩ meet
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
