module

public import Mine.EndWorn
public import Anchor22.Fill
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

/-! A row with at most E empty pitches and no loss is full after E stretches of 2600 dwells, not E+1: each stretch
either has no arrival, and then the row was full at its start, or it fills a pitch. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {r : Rims j.s} {i k m n E : ℕ}
  {a b c g s t u v w : Time}

/-- As many windows as there are empty pitches, without a loss: one of them has no arrival, or the band is full at
the end. -/
theorem fill_count {s : ℕ → Time} (mono : Monotone s) (few : (e.bare r (s 0)).card ≤ E)
    (none : ∀ k, r.L ≤ k → k < r.R → ¬fell j e.y k (s 0) (s E)) :
    (∃ i < E, ¬e.arrival r (s i) (s (i+1))) ∨
      ∀ k, r.L ≤ k → k < r.R → member j.A (Seventeen.baseAt j.A e.y k) (s E) := by
  by_contra h
  rw [not_or] at h
  obtain ⟨all,hole⟩ := h
  push Not at all hole
  obtain ⟨k₀,lk₀,kr₀,gone₀⟩ := hole
  choose! K lo hi off t date on using all
  have apart {i q : ℕ} (lt : i < q) (hq : q < E) : K i ≠ K q := by
    intro same
    have il : i < E := by omega
    apply off q hq
    rw [←same]
    exact stays_member (none _ (lo i il) (hi i il))
      ((mono (Nat.zero_le i)).trans (date i il).1.le)
      ((date i il).2.trans (mono (by omega))) (mono (by omega)) (on i il)
  have inj : Set.InjOn K (Finset.range E : Finset ℕ) := by
    intro i hi q hq eq
    have a := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have b := Finset.mem_range.mp (Finset.mem_coe.mp hq)
    rcases lt_trichotomy i q with c|c|c
    · exact absurd eq (apart c b)
    · exact c
    exact absurd eq.symm (apart c a)
  have sub : (Finset.range E).image K ⊆ e.bare r (s 0) := by
    intro k hk
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hk
    have a := Finset.mem_range.mp hi'
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨lo i a,hi i a⟩,fun here => off i a ?_⟩
    exact stays_member (none _ (lo i a) (hi i a)) le_rfl (mono (Nat.zero_le i)) (mono a.le) here
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_image_of_injOn inj,Finset.card_range]; exact few)
  have mem : k₀ ∈ e.bare r (s 0) := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨lk₀,kr₀⟩,fun here =>
    gone₀ (stays_member (none _ lk₀ kr₀) le_rfl (mono (Nat.zero_le E)) le_rfl here)⟩
  rw [←eq] at mem
  obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp mem
  have a := Finset.mem_range.mp hi'
  exact gone₀ (stays_member (none _ lk₀ kr₀) ((mono (Nat.zero_le i)).trans (date i a).1.le)
    ((date i a).2.trans (mono a)) le_rfl (on i a))

/-- `brim_full_from` with one stretch of 2600 dwells less. -/
theorem Urgent.brim_full_sharp (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (shape : e.Brim r) (last : t ≤ v+60000000*j.s.high)
    (out : e.heldFlanks r a t) (base : v+51190*j.s.high ≤ s) (few : (e.bare r s).card ≤ E)
    (long : pace j s E ≤ t) (none : ∀ k, r.L ≤ k → k < r.R → ¬fell j e.y k s t)
    (clean : j.Swept e.y r s t) (rim : ¬j.RimLate e.y s t) :
    ∀ w ∈ Set.Icc (pace j s E) t, ∀ k < j.s.Q, member j.A (Seventeen.baseAt j.A e.y k) w := by
  have first : pace j s 0 = s := by simp [pace]
  have low (n : ℕ) : s ≤ pace j s n := le_self_add
  have fin (n : ℕ) (hn : n ≤ E) : pace j s n ≤ t := (pace_mono j s hn).trans long
  have outer (w : Time) (hw : w ∈ Set.Icc (pace j s E) t) (k : ℕ) (on : k < j.s.Q) (band : ¬(r.L ≤ k ∧ k < r.R)) :
      member j.A (Seventeen.baseAt j.A e.y k) w :=
    (out k ⟨on,by omega⟩ w ⟨le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
      ((le_self_add.trans base).trans ((low _).trans hw.1)))),hw.2⟩)
  rcases fill_count (e:=e) (r:=r) (E:=E) (pace_mono j s) (by rwa [first])
    (fun k lk kr bad => none k lk kr (fell_mono (low 0) long bad)) with ⟨c,hc,same⟩|full
  swap
  · intro w hw k on
    by_cases band : r.L ≤ k ∧ k < r.R
    · exact stays_member (none k band.1 band.2) (low E) hw.1 hw.2 (full k band.1 band.2)
    exact outer w hw k on band
  have seen : e.heldFlanks r a (pace j s (c+1)) := fun k o z y =>
    out k o z ⟨y.1,y.2.trans (fin (c+1) (by omega))⟩
  obtain ⟨D,hD⟩ := exists_add_of_le (base.trans (low c))
  have pu : purged j.A (v+45490*j.s.high+D) = pace j s c := by
    rw [hD]; change v+45490*j.s.high+D+5700*j.s.high = _; ring
  have ord : pace j s c ≤ pace j s (c+1) := pace_mono j s (Nat.le_succ c)
  have fixed : Support.Fixed j e.y r (pace j s c) (pace j s (c+1)) := by
    have := q.fixed_by_flanks (u:=v+45490*j.s.high+D) (t:=pace j s (c+1)) f init big shape le_self_add
      (by rw [pu]; exact ord) ((fin (c+1) (by omega)).trans last) seen
      (fun k lk kr bad => none k lk kr (fell_mono (by rw [pu]; exact low c)
        (fin (c+1) (by omega)) bad)) (by rw [pu]; exact same)
      (by rw [pu]; exact clean.shorter (low c) (fin (c+1) (by omega)))
    rwa [pu] at this
  have date : v+5654*j.s.high ≤ pace j s c :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (base.trans (low c))
  have full := q.brim_no_hole f shape fixed date (le_of_eq (by unfold pace; push_cast; ring))
    ((fin (c+1) (by omega)).trans last)
    (clean.shorter (low c) (fin (c+1) (by omega))) (fun h => rim (h.wider (low c) (fin (c+1) (by omega))))
  have start : pace j s c ≤ pace j s E := pace_mono j s (by omega)
  intro w hw k on
  by_cases band : r.L ≤ k ∧ k < r.R
  · exact stays_member (none k band.1 band.2) (low c) (start.trans hw.1) hw.2 (full k on)
  exact outer w hw k on band

/-- `brim_worn_from` with one stretch of 2600 dwells less. -/
theorem Urgent.brim_worn_sharp (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (shape : e.Brim r) (last : w ≤ v+60000000*j.s.high)
    (out : e.heldFlanks r a w) (base : v+51190*j.s.high ≤ s) (few : (e.bare r s).card ≤ E)
    (lk : r.L ≤ k) (kr : k < r.R) (bad : e.falls k s w)
    (least : ∀ n z, r.L ≤ n → n < r.R → e.falls n s z → w ≤ z)
    (dry : e.settledDry r s w)
    (long : pace j s E+4001*j.s.high ≤ w)
    (swept : j.Swept e.y r s w) (rim : ¬j.RimLate e.y s w) :
    (∃ g c b', e.Worn r s g c b' w k ∧ ∀ z ∈ Set.Icc c g, ∀ k, r.L ≤ k → k < r.R → ¬e.forged k z) ∨
      e.armed s w k := by
  obtain ⟨sw,gone,c₀,sc₀,cw₀,old⟩ := bad
  have none (T : Time) (Tw : T < w) (n) (ln : r.L ≤ n) (nr : n < r.R) : ¬fell j e.y n s T := by
    rintro ⟨z,hz,h⟩
    exact absurd (least n z ln nr h) (not_le.mpr (hz.2.trans_lt Tw))
  have rows := span_rows (u:=v+45490*j.s.high) q.hit q.room le_self_add last
  have ps : purged j.A (v+45490*j.s.high) = v+51190*j.s.high := by
    change v+45490*j.s.high+5700*j.s.high = _; ring
  have on : k < j.s.Q := kr.trans_le r.inside
  have safe := rows k on
  rw [ps] at safe
  have sw' : s ≤ w := sc₀.trans cw₀.le
  obtain ⟨b',act,mem⟩ := outgoing cw₀ (safe.check (.inl rfl) (base.trans sw') le_rfl) sw old
  have late : pace j s E+2600*j.s.high+1400*j.s.high ≤ b' := by
    have h : pace j s E+2600*j.s.high+1400*j.s.high+j.s.high < b'+j.s.high := by
      refine lt_of_le_of_lt (le_trans (le_of_eq ?_) long) act.short
      ring
    exact (lt_of_add_lt_add_right h).le
  obtain ⟨D,hD⟩ := exists_add_of_le late
  let C : Time := pace j s E+2600*j.s.high+D
  have cb : C+1400*j.s.high = b' := by rw [hD]; change pace j s E+2600*j.s.high+D+_ = _; ring
  have pc : pace j s E ≤ C := le_self_add.trans le_self_add
  have sc : s ≤ C := le_self_add.trans pc
  have cbl : C ≤ b' := cb ▸ le_self_add
  have seen : e.heldFlanks r a b' := fun n o z y => out n o z ⟨y.1,y.2.trans act.before.le⟩
  have lb := act.before.le.trans last
  have whole := q.brim_full_sharp f init big shape lb seen base few (pc.trans cbl) (none b' act.before)
    (swept.shorter le_rfl act.before.le) (fun h => rim (h.wider le_rfl act.before.le))
  let A : Time := pace j s E
  have sA : s ≤ A := le_self_add
  have Ab : A ≤ b' := pc.trans cbl
  obtain ⟨D',hD'⟩ := exists_add_of_le (base.trans sA)
  have pu : purged j.A (v+45490*j.s.high+D') = A := by
    rw [hD']; change v+45490*j.s.high+D'+5700*j.s.high = _; ring
  have fixed₀ : Support.Fixed j e.y r A b' := by
    have := q.fixed_by_flanks (u:=v+45490*j.s.high+D') (t:=b') f init big shape le_self_add
      (by rw [pu]; exact Ab) lb seen
      (fun n ln nr hurt => none b' act.before n ln nr (fell_mono (by rw [pu]; exact sA) le_rfl hurt))
      (by
        rw [pu]
        exact fun ⟨n,_,nr,gone',_⟩ => gone' (whole _ ⟨le_rfl,Ab⟩ n (nr.trans_le r.inside)))
      (by rw [pu]; exact swept.shorter sA act.before.le)
    rwa [pu] at this
  have clean := dry A b' sA act.before.le (le_trans (le_of_eq (by
    change pace j s E+_ = _; ring)) late) fixed₀ (whole A ⟨le_rfl,Ab⟩)
  have warm : A+390*j.s.high ≤ C :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans le_self_add
  have fixed : Support.Fixed j e.y r C b' := fixed₀.cut pc cbl le_rfl
  let z : Time := C+1133*j.s.high
  have zb : z+267*j.s.high = b' := by
    rw [←cb]; change C+1133*j.s.high+267*j.s.high = _; ring
  have g₀ : z+j.s.high+266*j.s.high = b' := by rw [←zb]; ring
  have cause := fixed.end_loss f on
    (fun t ht fray bad => clean t ⟨warm.trans ht.1,ht.2⟩ k lk kr
      ⟨fixed.run on ⟨cbl,le_rfl⟩ mem |>.live t ht,bad,fray⟩) (u:=z)
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) zb mem act gone
  have wide {t : Time} (ht : t ∈ Set.Icc C b') : t ∈ Set.Icc s w := ⟨sc.trans ht.1,ht.2.trans act.before.le⟩
  rcases cause with spent|⟨tip,t,ht,meet⟩|⟨tip,t,ht,meet⟩
  rotate_left
  · exact .inr (.inl ⟨tip,t,wide ht,meet⟩)
  · exact .inr (.inr ⟨tip,t,wide ht,meet⟩)
  exact .inl ⟨z+j.s.high,C,b',⟨lk,kr,fixed,sc,cb,g₀,act.before,act.short,mem,gone,spent⟩,
    fun t ht => clean t ⟨warm.trans ht.1,ht.2.trans (g₀ ▸ le_self_add)⟩⟩

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
