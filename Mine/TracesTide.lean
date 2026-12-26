module

public import Mine.NearFull
public import Mine.TracesSettle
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

/-! Counting losses by the original members. The stretches here start at any date, not at a slot. The row is
full after one short window more than there are empty pitches; the next loss is then that of a worn member;
there are at most two of those. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n E : ℕ} {a b c g s t u v w : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}

theorem real_le {x y : Time} : x ≤ y ↔ (x:ℝ) ≤ (y:ℝ) := NNReal.coe_le_coe.symm
theorem real_lt {x y : Time} : x < y ↔ (x:ℝ) < (y:ℝ) := NNReal.coe_lt_coe.symm

/-- Empty pitches of the band. -/
def bare (e : j.RecoveryWindow) (r : Rims j.s) (s : Time) : Finset ℕ :=
  (Finset.Ico r.L r.R).filter (fun k => ¬member j.A (Seventeen.baseAt j.A e.y k) s)

/-- One window more than there are empty pitches, without a loss: one of them has no arrival. -/
theorem still_count {s : ℕ → Time} (mono : Monotone s) (few : (e.bare r (s 0)).card ≤ E)
    (none : ∀ k, r.L ≤ k → k < r.R → ¬fell j e.y k (s 0) (s (E+1))) :
    ∃ i ≤ E, ¬e.arrival r (s i) (s (i+1)) := by
  by_contra! all
  choose! K lo hi off t date on using all
  have apart {i q : ℕ} (lt : i < q) (hq : q ≤ E) : K i ≠ K q := by
    intro same
    have il : i ≤ E := by omega
    apply off q hq
    rw [←same]
    exact stays_member (none _ (lo i il) (hi i il))
      ((mono (Nat.zero_le i)).trans (date i il).1.le)
      ((date i il).2.trans (mono (by omega))) (mono (by omega)) (on i il)
  have inj : Set.InjOn K (Finset.range (E+1) : Finset ℕ) := by
    intro i hi q hq eq
    have a := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have b := Finset.mem_range.mp (Finset.mem_coe.mp hq)
    rcases lt_trichotomy i q with c|c|c
    · exact absurd eq (apart c (by omega))
    · exact c
    exact absurd eq.symm (apart c (by omega))
  have size := Finset.card_le_card_of_injOn (t:=e.bare r (s 0)) K
    (fun i hi' => by
      have a := Finset.mem_range.mp (Finset.mem_coe.mp hi')
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨lo i (by omega),hi i (by omega)⟩,fun here => off i (by omega) ?_⟩)
      exact stays_member (none _ (lo i (by omega)) (hi i (by omega))) le_rfl (mono (Nat.zero_le i))
        (mono (by omega)) here) inj
  rw [Finset.card_range] at size
  omega

/-- The windows of 2600 dwells from s on. -/
def pace (j : Stage p d) (s : Time) (n : ℕ) : Time := s+(n:Time)*(2600*j.s.high)

theorem pace_mono (j : Stage p d) (s : Time) : Monotone (pace j s) := fun _ _ h => by
  unfold pace
  gcongr

theorem Urgent.full_from (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Lane r) (last : t ≤ v+60000000*j.s.high)
    (out : e.planted r a t) (base : v+51190*j.s.high ≤ s) (few : (e.bare r s).card ≤ E)
    (long : pace j s (E+1) ≤ t) (none : ∀ k, r.L ≤ k → k < r.R → ¬fell j e.y k s t) :
    ∀ w ∈ Set.Icc (pace j s (E+1)) t, ∀ k < j.s.Q, member j.A (Seventeen.baseAt j.A e.y k) w := by
  have first : pace j s 0 = s := by simp [pace]
  have low (n : ℕ) : s ≤ pace j s n := le_self_add
  have fin (n : ℕ) (hn : n ≤ E+1) : pace j s n ≤ t := (pace_mono j s hn).trans long
  obtain ⟨c,hc,same⟩ := still_count (e:=e) (r:=r) (E:=E) (pace_mono j s) (by rwa [first])
    (fun k lk kr bad => none k lk kr (fell_mono (low 0) long bad))
  have seen : e.planted r a (pace j s (c+1)) := fun k o z y =>
    out k o z ⟨y.1,y.2.trans (fin (c+1) (by omega))⟩
  obtain ⟨D,hD⟩ := exists_add_of_le (base.trans (low c))
  have pu : purged j.A (v+45490*j.s.high+D) = pace j s c := by
    rw [hD]; change v+45490*j.s.high+D+5700*j.s.high = _; ring
  have ord : pace j s c ≤ pace j s (c+1) := pace_mono j s (Nat.le_succ c)
  have fixed : Support.Fixed j e.y r (pace j s c) (pace j s (c+1)) := by
    have := q.fixedSpan (u:=v+45490*j.s.high+D) (t:=pace j s (c+1)) f init big lane le_self_add
      (by rw [pu]; exact ord) ((fin (c+1) (by omega)).trans last) seen
      (fun k lk kr bad => none k lk kr (fell_mono (by rw [pu]; exact low c)
        (fin (c+1) (by omega)) bad)) (by rw [pu]; exact same)
    rwa [pu] at this
  have date : v+5654*j.s.high ≤ pace j s c :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (base.trans (low c))
  have full := q.no_hole f lane fixed date (le_of_eq (by unfold pace; push_cast; ring))
    ((fin (c+1) (by omega)).trans last) seen
  have start : pace j s c ≤ pace j s (E+1) := pace_mono j s (by omega)
  intro w hw k on
  by_cases band : r.L ≤ k ∧ k < r.R
  · exact stays_member (none k band.1 band.2) (low c) (start.trans hw.1) hw.2 (full k on)
  exact (out k ⟨on,by omega⟩ w ⟨le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    ((le_self_add.trans base).trans ((low _).trans hw.1)))),hw.2⟩).1

/-- A loss at w that ends a stay of which some part lies after s. -/
def falls (e : j.RecoveryWindow) (k : ℕ) (s w : Time) : Prop :=
  switch j.A.h (Seventeen.baseAt j.A e.y k) w ∧ ¬member j.A (Seventeen.baseAt j.A e.y k) w ∧
    ∃ c, s ≤ c ∧ c < w ∧ ∀ u ∈ Set.Ico c w, member j.A (Seventeen.baseAt j.A e.y k) u

theorem falls.back (h : e.falls k t w) (st : s ≤ t) : e.falls k s w := by
  obtain ⟨sw,gone,c,tc,cw,old⟩ := h
  exact ⟨sw,gone,c,st.trans tc,cw,old⟩

theorem falls.after (h : e.falls k s w) : s < w := by
  obtain ⟨_,_,c,sc,cw,_⟩ := h
  exact sc.trans_lt cw

/-- The first loss after s, if there is one. -/
theorem first_fall (r : Rims j.s) (bad : ∃ k w, r.L ≤ k ∧ k < r.R ∧ w ≤ t ∧ e.falls k s w) :
    ∃ k w, r.L ≤ k ∧ k < r.R ∧ w ≤ t ∧ e.falls k s w ∧
      ∀ n z, r.L ≤ n → n < r.R → e.falls n s z → w ≤ z := by
  let L : Set Time := {w | w ≤ t ∧ ∃ k, r.L ≤ k ∧ k < r.R ∧ e.falls k s w}
  have fin : L.Finite := by
    refine ((Finset.Ico r.L r.R).finite_toSet.biUnion (fun k _ =>
      j.ground.regular.finite (Seventeen.baseAt j.A e.y k) t)).subset ?_
    rintro w ⟨hw,k,lk,kr,sw,_⟩
    exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨lk,kr⟩)) ⟨hw,sw⟩
  obtain ⟨k₀,w₀,l₀,r₀,t₀,h₀⟩ := bad
  obtain ⟨w,⟨hw,k,lk,kr,h⟩,least⟩ := Set.exists_min_image L id fin ⟨w₀,t₀,k₀,l₀,r₀,h₀⟩
  refine ⟨k,w,lk,kr,hw,h,fun n z ln nr hz => ?_⟩
  by_contra! lt
  exact absurd (least z ⟨lt.le.trans hw,n,ln,nr,hz⟩) (not_le.mpr lt)

/-- No band member is forged from 390 dwells on in a full constant stretch of 4000 dwells between s and t. -/
def settledDry (e : j.RecoveryWindow) (r : Rims j.s) (s t : Time) : Prop :=
  ∀ c b, s ≤ c → b ≤ t → c+4000*j.s.high ≤ b → Support.Fixed j e.y r c b →
    (∀ k < j.s.Q, member j.A (Seventeen.baseAt j.A e.y k) c) →
    ∀ z ∈ Set.Icc (c+390*j.s.high) b, ∀ k, r.L ≤ k → k < r.R → ¬e.forged k z

/-- The first loss after s, when it comes late, is that of a worn member. -/
theorem Urgent.worn_from (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Lane r) (last : w ≤ v+60000000*j.s.high)
    (out : e.planted r a w) (base : v+51190*j.s.high ≤ s) (few : (e.bare r s).card ≤ E)
    (lk : r.L ≤ k) (kr : k < r.R) (bad : e.falls k s w)
    (least : ∀ n z, r.L ≤ n → n < r.R → e.falls n s z → w ≤ z)
    (dry : e.settledDry r s w)
    (long : pace j s (E+1)+4001*j.s.high ≤ w) : ∃ g c b', e.Worn r s g c b' w k ∧
      ∀ z ∈ Set.Icc c g, ∀ k, r.L ≤ k → k < r.R → ¬e.forged k z := by
  obtain ⟨sw,gone,c₀,sc₀,cw₀,old⟩ := bad
  have none (T : Time) (Tw : T < w) (n) (ln : r.L ≤ n) (nr : n < r.R) : ¬fell j e.y n s T := by
    rintro ⟨z,hz,h⟩
    exact absurd (least n z ln nr h) (not_le.mpr (hz.2.trans_lt Tw))
  have rows := span_rows (u:=v+45490*j.s.high) q.hit q.room le_self_add last
  have ps : purged j.A (v+45490*j.s.high) = v+51190*j.s.high := by
    change v+45490*j.s.high+5700*j.s.high = _; ring
  have on : k < j.s.Q := by have := lane.h; omega
  have safe := rows k on
  rw [ps] at safe
  have sw' : s ≤ w := sc₀.trans cw₀.le
  obtain ⟨b',act,mem⟩ := outgoing cw₀ (safe.check (.inl rfl) (base.trans sw') le_rfl) sw old
  have late : pace j s (E+1)+2600*j.s.high+1400*j.s.high ≤ b' := by
    have h : pace j s (E+1)+2600*j.s.high+1400*j.s.high+j.s.high < b'+j.s.high := by
      refine lt_of_le_of_lt (le_trans (le_of_eq ?_) long) act.short
      ring
    exact (lt_of_add_lt_add_right h).le
  obtain ⟨D,hD⟩ := exists_add_of_le late
  let C : Time := pace j s (E+1)+2600*j.s.high+D
  have cb : C+1400*j.s.high = b' := by rw [hD]; change pace j s (E+1)+2600*j.s.high+D+_ = _; ring
  have pc : pace j s (E+1) ≤ C := le_self_add.trans le_self_add
  have sc : s ≤ C := le_self_add.trans pc
  have cbl : C ≤ b' := cb ▸ le_self_add
  have seen : e.planted r a b' := fun n o z y => out n o z ⟨y.1,y.2.trans act.before.le⟩
  have lb := act.before.le.trans last
  have whole := q.full_from f init big lane lb seen base few (pc.trans cbl) (none b' act.before)
  let A : Time := pace j s (E+1)
  have sA : s ≤ A := le_self_add
  have Ab : A ≤ b' := pc.trans cbl
  obtain ⟨D',hD'⟩ := exists_add_of_le (base.trans sA)
  have pu : purged j.A (v+45490*j.s.high+D') = A := by
    rw [hD']; change v+45490*j.s.high+D'+5700*j.s.high = _; ring
  have fixed₀ : Support.Fixed j e.y r A b' := by
    have := q.fixedSpan (u:=v+45490*j.s.high+D') (t:=b') f init big lane le_self_add
      (by rw [pu]; exact Ab) lb seen
      (fun n ln nr hurt => none b' act.before n ln nr (fell_mono (by rw [pu]; exact sA) le_rfl hurt))
      (by
        rw [pu]
        exact fun ⟨n,_,nr,gone',_⟩ => gone' (whole _ ⟨le_rfl,Ab⟩ n (by have := lane.h; omega)))
    rwa [pu] at this
  have clean := dry A b' sA act.before.le (le_trans (le_of_eq (by
    change pace j s (E+1)+_ = _; ring)) late) fixed₀ (whole A ⟨le_rfl,Ab⟩)
  have warm : A+390*j.s.high ≤ C :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans le_self_add
  have fixed : Support.Fixed j e.y r C b' := fixed₀.cut pc cbl le_rfl
  let z : Time := C+1133*j.s.high
  have zb : z+267*j.s.high = b' := by
    rw [←cb]; change C+1133*j.s.high+267*j.s.high = _; ring
  have g₀ : z+j.s.high+266*j.s.high = b' := by rw [←zb]; ring
  obtain ⟨spent,_⟩ := fixed.loss f lane.l lane.h lk kr
    (fun t ht fray bad => clean t ⟨warm.trans ht.1,ht.2⟩ k lk kr
      ⟨fixed.run on ⟨cbl,le_rfl⟩ mem |>.live t ht,bad,fray⟩) (u:=z)
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) zb mem act gone
    (q.tied f lane.cover (((le_self_add.trans q.land.near.le).trans q.land.drySide.le).trans
      (le_self_add.trans (base.trans sc))) lb seen)
  exact ⟨z+j.s.high,C,b',⟨lk,kr,fixed,sc,cb,g₀,act.before,act.short,mem,gone,spent⟩,
    fun t ht => clean t ⟨warm.trans ht.1,ht.2.trans (g₀ ▸ le_self_add)⟩⟩

/-- Three worn losses, one after another, are impossible within 1,549,000 dwells. -/
theorem Urgent.no_three_worn (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Lane r) {S P : Fin 3 → _} {G C B W : Fin 3 → Time}
    (worn : ∀ n, e.Worn r (S n) (G n) (C n) (B n) (W n) (P n))
    (step₁ : W 0 ≤ C 1) (step₂ : W 1 ≤ C 2) (start : v+51190*j.s.high ≤ C 0)
    (last : W 2 ≤ t) (budget : t ≤ v+60000000*j.s.high)
    (span : t ≤ v+1600190*j.s.high) (out : e.planted r a t)
    (dry : ∀ z ∈ Set.Icc (C 0) (G 0), ∀ k, r.L ≤ k → k < r.R → ¬e.forged k z) : False := by
  have GB (n) : G n ≤ B n := by rw [←(worn n).mark]; exact le_self_add
  have BW (n) : B n ≤ W n := (worn n).read.le
  have CG (n) : C n+1134*j.s.high = G n := by
    have h : C n+1134*j.s.high+266*j.s.high = G n+266*j.s.high := by
      rw [(worn n).mark,←(worn n).long]; ring
    exact add_right_cancel h
  have CW (n) : C n ≤ W n := (le_self_add.trans (CG n).le).trans ((GB n).trans (BW n))
  have order (n n' : Fin 3) (h : n < n') : W n ≤ C n' := by
    fin_cases n <;> fin_cases n' <;> simp at h ⊢
    · exact step₁
    · exact step₁.trans ((CW 1).trans step₂)
    · exact step₂
  have WT (n) : W n ≤ t := by
    fin_cases n
    · exact (order 0 2 (by decide)).trans ((CW 2).trans last)
    · exact step₂.trans ((CW 2).trans last)
    exact last
  have GT (n) : G n ≤ t := (GB n).trans ((BW n).trans (WT n))
  have rows := span_rows (u:=v+45490*j.s.high) q.hit q.room le_self_add budget
  have ps : purged j.A (v+45490*j.s.high) = v+51190*j.s.high := by
    change v+45490*j.s.high+5700*j.s.high = _; ring
  rw [ps] at rows
  have after (n) : C 0 ≤ C n := by
    rcases eq_or_ne n 0 with rfl|ne
    · exact le_rfl
    exact (CW 0).trans (order 0 n (Fin.pos_of_ne_zero ne))
  have tops (n) : G 0 ≤ G n := by rw [←CG 0,←CG n]; exact add_le_add_left (after n) _
  have near (n) : G n ≤ C 0+((1549000:ℕ):Time)*j.s.high := by
    refine (GT n).trans (span.trans ?_)
    refine le_trans (le_of_eq ?_) (add_le_add_left start _)
    push_cast; ring
  have run (n) : MemberRun j.A (Seventeen.baseAt j.A e.y (P n)) (C 0) (G n) := by
    have on : P n < j.s.Q := by have := (worn n).hi; have := lane.h; omega
    refine spent_resident f ((rows _ on).narrow start (GT n))
      (q.band_young f init big (worn n).hi start ((GT n).trans budget))
      ((after n).trans (le_self_add.trans (CG n).le)) (near n) ?_ (worn n).spent
    have on' := (worn n).fixed
    refine (on'.run on ⟨on'.order,le_rfl⟩ (worn n).live).live _ ⟨le_self_add.trans (CG n).le,GB n⟩
  have differ (n n' : Fin 3) (h : n < n') : P n ≠ P n' := by
    intro eq
    refine (worn n).gone ?_
    rw [eq]
    exact (run n').live _ ⟨(after n).trans (CW n),(order n n' h).trans (le_self_add.trans (CG n').le)⟩
  have inj : Function.Injective P := by
    intro n n' eq
    by_contra ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact differ n n' h eq
    exact differ n' n h eq.symm
  have big {s t : Time} (st : s ≤ t) : C 0+s*j.s.high ≤ C 0+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have first := (worn 0).fixed.cut le_rfl (le_self_add.trans (CG 0).le) (GB 0)
  have mid : C 0+440*j.s.high ≤ G 0 := (big (by norm_num)).trans (CG 0).le
  have ac : a ≤ C 0 := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    (le_self_add.trans start)))
  have dry₀ : ∀ n < j.s.Q, ∀ z ∈ Set.Icc (C 0) (G 0), member j.A (Seventeen.baseAt j.A e.y n) z →
      Support.frayed j e.y n z →
      ¬((j.fields.repair (j.h (Seventeen.baseAt j.A e.y n) z)).doomed = true ∧
        j.s.U-2*j.s.Q < (j.fields.repair (j.h (Seventeen.baseAt j.A e.y n) z)).age.val) := by
    intro n on z hz live fray old
    have top := hz.2.trans (GT 0)
    by_cases band : r.L ≤ n ∧ n < r.R
    · exact dry z hz n band.1 band.2 ⟨live,old,fray⟩
    exact q.near_dry lane.cover.near_clear ⟨on,by omega⟩
      ⟨ac.trans hz.1,(top.trans budget).trans q.room.le⟩ (top.trans budget)
      (fun n o z' y => out n o z' ⟨y.1,y.2.trans top⟩) old
  refine q.no_three f lane (first.cut le_rfl le_self_add mid)
    (big (by norm_num)) start ((mid.trans (GT 0)).trans budget)
    (fun k o z y => out k o z ⟨y.1,y.2.trans (mid.trans (GT 0))⟩) P inj
    (fun n => (worn n).lo) (fun n => (worn n).hi)
    (fun n => (run n).until le_self_add (mid.trans (tops n))) (fun n => ?_)
  refine first.exposed_late f lane.l lane.h (worn n).lo (worn n).hi
    ((run n).until (le_self_add.trans (CG 0).le) (tops n)) dry₀ (fun z hz => ?_)
    (q.tied f lane.cover ac ((GT 0).trans budget) (fun k o z y => out k o z ⟨y.1,y.2.trans (GT 0)⟩))
    (big (by norm_num)) ?_
  · obtain ⟨i,_,lt,gt,open'⟩ := spent_open (run n) (near n) (worn n).spent
      ((big (by norm_num)).trans hz.1) (hz.2.trans (tops n))
    exact ⟨i,lt,gt,open'⟩
  rw [add_assoc,←add_mul]
  exact (big (by norm_num)).trans (CG 0).le
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.worn_from
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.no_three_worn
