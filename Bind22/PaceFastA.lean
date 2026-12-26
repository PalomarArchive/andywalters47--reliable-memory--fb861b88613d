module

public import Bind22.EarlyFeedC
public import Bind22.FeedFill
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

/-! The fill of an opening at an end at a faster pace. `brim_no_hole` asks for 2600 quiet dwells; its proof uses a turn of
duty of 2174 dwells that starts 362 dwells into this stretch. Of the 2174, preparation costs 4 and the service window costs
1902. That leaves 268 dwells, of which `MemberRun.free` needs 267. The
theorems that count stretches are repeated for any pace P ≥ 2536. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {r : Rims j.s} {i k m n E P : ℕ}
  {a b c g s t u v w : Time}

/-- n stretches of P dwells after s. -/
def pace' (j : Stage p d) (P : ℕ) (s : Time) (n : ℕ) : Time := s+(n:Time)*((P:Time)*j.s.high)

theorem pace'_mono (j : Stage p d) (P : ℕ) (s : Time) : Monotone (pace' j P s) := fun _ _ h => by
  unfold pace'
  gcongr

theorem pace'_step (j : Stage p d) (s : Time) (n : ℕ) (hP : 2536 ≤ P) :
    pace' j P s n+2536*j.s.high ≤ pace' j P s (n+1) := by
  have : pace' j P s (n+1) = pace' j P s n+(P:Time)*j.s.high := by unfold pace'; push_cast; ring
  rw [this]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hP) zero_le) _

theorem pace'_eq (j : Stage p d) (s : Time) (n : ℕ) : pace' j 2600 s n = pace j s n := by
  unfold pace' pace
  norm_num

/-- No pitch is missing in a stretch of 2536 dwells with constant membership, also at an end. -/
theorem Urgent.brim_no_hole' (q : e.Urgent i v a b) (f : funded j.s)
    (shape : e.Brim r) (h : Support.Fixed j e.y r c g)
    (later : v+5654*j.s.high ≤ c) (long : c+2536*j.s.high ≤ g)
    (last : g ≤ v+60000000*j.s.high)
    (clean : j.Swept e.y r c g) (rim : ¬j.RimLate e.y c g) :
    ∀ k < j.s.Q, member j.A (Seventeen.baseAt j.A e.y k) c := by
  by_contra! hole
  obtain ⟨k₀,on₀,gone₀⟩ := hole
  have inside : r.L ≤ k₀ ∧ k₀ < r.R := by
    by_contra out
    exact gone₀ (h.outside k₀ on₀ (by omega))
  obtain ⟨n₀,hn₀,at₀⟩ := r.covers inside.1 inside.2
  have some₀ : ∃ n, n < r.length ∧ ¬member j.A (r.point j.A e.y (n+1)) c :=
    ⟨n₀,hn₀,by unfold Rims.point; rw [at₀]; exact gone₀⟩
  obtain ⟨n,⟨turn,empty⟩,least⟩ : ∃ n, (n < r.length ∧ ¬member j.A (r.point j.A e.y (n+1)) c) ∧
      ∀ m < n, ¬(m < r.length ∧ ¬member j.A (r.point j.A e.y (m+1)) c) :=
    ⟨Nat.find some₀,Nat.find_spec some₀,fun m hm => Nat.find_min some₀ hm⟩
  have donor : member j.A (r.point j.A e.y n) c := by
    cases n with
    | zero => exact h.outside _ r.donor.1 r.donor.2.1
    | succ n =>
      by_contra no
      exact least n (Nat.lt_succ_self n) ⟨by omega,no⟩
  have big {s t : Time} (st : s ≤ t) : c+s*j.s.high ≤ c+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have top : c+362*j.s.high+2174*j.s.high ≤ g := by
    rw [add_assoc,←add_mul]
    exact (big (by norm_num)).trans long
  have solo := h.solo f turn donor empty (c:=c+362*j.s.high) le_rfl top
    (.inr fun t ht => h.deep_kept f turn (ht.2.trans top)
      (h.read_depth f turn donor empty ht.1 (ht.2.trans top))
      t le_rfl (ht.2.trans top))
  let u : Time := c+362*j.s.high+4*j.s.high
  have ue : u = c+366*j.s.high := by change c+362*j.s.high+4*j.s.high = _; ring
  have fin : stepEnd j.A u = c+2268*j.s.high := by
    change c+362*j.s.high+4*j.s.high+1902*j.s.high = _; ring
  have cg : stepEnd j.A u+267*j.s.high ≤ g := by
    rw [fin,add_assoc,←add_mul]
    exact (big (by norm_num)).trans long
  have ug : stepEnd j.A u ≤ g := le_self_add.trans cg
  have vu : v ≤ u := by
    rw [ue]
    exact (le_self_add.trans later).trans le_self_add
  have aim := r.motion turn
  have shoulder := solo.shoulder j.fills (actualFast j) (actualStrict j).watch (actualReset j)
    j.writesFace (fun _ => rfl)
  have gap (t : Time) (ht : t ∈ Set.Icc c g) : ¬member j.A (r.point j.A e.y (n+1)) t :=
    fun m => empty (h.early _ (aim.2.1.trans_le r.inside) t ht m)
  have cu : c ≤ u := by rw [ue]; exact le_self_add
  have warm : v+20*j.s.high ≤ c :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans later
  have gu : c+2*j.s.high ≤ u := by rw [ue]; exact big (by norm_num)
  have big₂ {z : Time} (first : u ≤ z) : c+200*j.s.high ≤ z := by
    refine le_trans ?_ first
    rw [ue]
    exact big (by norm_num)
  have rivals : Rivals j.A j.portal (r.point j.A e.y (n+1)) r.rightward u (stepEnd j.A u) := by
    refine ⟨?_,?_,fun t first stop _ => q.brim_free f shape clean aim.1 aim.2.1 warm last
      (big₂ first) (cu.trans first) (stop.trans ug),?_⟩
    · intro y at₀ t first stop wait
      exact q.brim_rival f shape clean rim aim.1 aim.2.1 at₀ warm last (gu.trans first) (stop.trans ug) wait
    · intro right t first stop wait _ _ _ paid
      exact q.verge_other f clean aim.1 aim.2.1 shape.near q.core.size rfl right warm last ⟨cu.trans first,stop.trans ug⟩ wait.1 paid
    exact fun y at₀ t first stop => q.swept_weak f clean aim.1 aim.2.1 at₀ warm last ⟨cu.trans first,stop.trans ug⟩
  obtain ⟨t,ut,tu,done⟩ := Seventeen.turn (j:=r.rightward) (x:=r.point j.A e.y (n+1)) (a:=u)
    (j.protocol f) j.fills j.writesFace (fun _ => ⟨q.service_zone (aim.2.1.trans_le r.inside) vu
      (ug.trans last),by rw [r.neighbor j.A e.y turn]; exact shoulder,rivals⟩)
  exact gap t ⟨cu.trans ut,tu.trans ug⟩ done

theorem Urgent.brim_full_from' (q : e.Urgent i v a b) (hP : 2536 ≤ P) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (shape : e.Brim r) (last : t ≤ v+60000000*j.s.high)
    (out : e.heldFlanks r a t) (base : v+51190*j.s.high ≤ s) (few : (e.bare r s).card ≤ E)
    (long : pace' j P s (E+1) ≤ t) (none : ∀ k, r.L ≤ k → k < r.R → ¬fell j e.y k s t)
    (clean : j.Swept e.y r s t) (rim : ¬j.RimLate e.y s t) :
    ∀ w ∈ Set.Icc (pace' j P s (E+1)) t, ∀ k < j.s.Q, member j.A (Seventeen.baseAt j.A e.y k) w := by
  have first : pace' j P s 0 = s := by simp [pace']
  have low (n : ℕ) : s ≤ pace' j P s n := le_self_add
  have fin (n : ℕ) (hn : n ≤ E+1) : pace' j P s n ≤ t := (pace'_mono j P s hn).trans long
  obtain ⟨c,hc,same⟩ := still_count (e:=e) (r:=r) (E:=E) (pace'_mono j P s) (by rwa [first])
    (fun k lk kr bad => none k lk kr (fell_mono (low 0) long bad))
  have seen : e.heldFlanks r a (pace' j P s (c+1)) := fun k o z y =>
    out k o z ⟨y.1,y.2.trans (fin (c+1) (by omega))⟩
  obtain ⟨D,hD⟩ := exists_add_of_le (base.trans (low c))
  have pu : purged j.A (v+45490*j.s.high+D) = pace' j P s c := by
    rw [hD]; change v+45490*j.s.high+D+5700*j.s.high = _; ring
  have ord : pace' j P s c ≤ pace' j P s (c+1) := pace'_mono j P s (Nat.le_succ c)
  have fixed : Support.Fixed j e.y r (pace' j P s c) (pace' j P s (c+1)) := by
    have := q.fixed_by_flanks (u:=v+45490*j.s.high+D) (t:=pace' j P s (c+1)) f init big shape le_self_add
      (by rw [pu]; exact ord) ((fin (c+1) (by omega)).trans last) seen
      (fun k lk kr bad => none k lk kr (fell_mono (by rw [pu]; exact low c)
        (fin (c+1) (by omega)) bad)) (by rw [pu]; exact same)
      (by rw [pu]; exact clean.shorter (low c) (fin (c+1) (by omega)))
    rwa [pu] at this
  have date : v+5654*j.s.high ≤ pace' j P s c :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (base.trans (low c))
  have full := q.brim_no_hole' f shape fixed date (pace'_step j s _ hP)
    ((fin (c+1) (by omega)).trans last)
    (clean.shorter (low c) (fin (c+1) (by omega))) (fun h => rim (h.wider (low c) (fin (c+1) (by omega))))
  have start : pace' j P s c ≤ pace' j P s (E+1) := pace'_mono j P s (by omega)
  intro w hw k on
  by_cases band : r.L ≤ k ∧ k < r.R
  · exact stays_member (none k band.1 band.2) (low c) (start.trans hw.1) hw.2 (full k on)
  exact (out k ⟨on,by omega⟩ w ⟨le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    ((le_self_add.trans base).trans ((low _).trans hw.1)))),hw.2⟩)

theorem Urgent.brim_worn_from' (q : e.Urgent i v a b) (hP : 2536 ≤ P) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (shape : e.Brim r) (last : w ≤ v+60000000*j.s.high)
    (out : e.heldFlanks r a w) (base : v+51190*j.s.high ≤ s) (few : (e.bare r s).card ≤ E)
    (lk : r.L ≤ k) (kr : k < r.R) (bad : e.falls k s w)
    (least : ∀ n z, r.L ≤ n → n < r.R → e.falls n s z → w ≤ z)
    (dry : e.settledDry r s w)
    (long : pace' j P s (E+1)+4001*j.s.high ≤ w)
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
  have late : pace' j P s (E+1)+2600*j.s.high+1400*j.s.high ≤ b' := by
    have h : pace' j P s (E+1)+2600*j.s.high+1400*j.s.high+j.s.high < b'+j.s.high := by
      refine lt_of_le_of_lt (le_trans (le_of_eq ?_) long) act.short
      ring
    exact (lt_of_add_lt_add_right h).le
  obtain ⟨D,hD⟩ := exists_add_of_le late
  let C : Time := pace' j P s (E+1)+2600*j.s.high+D
  have cb : C+1400*j.s.high = b' := by rw [hD]; change pace' j P s (E+1)+2600*j.s.high+D+_ = _; ring
  have pc : pace' j P s (E+1) ≤ C := le_self_add.trans le_self_add
  have sc : s ≤ C := le_self_add.trans pc
  have cbl : C ≤ b' := cb ▸ le_self_add
  have seen : e.heldFlanks r a b' := fun n o z y => out n o z ⟨y.1,y.2.trans act.before.le⟩
  have lb := act.before.le.trans last
  have whole := q.brim_full_from' hP f init big shape lb seen base few (pc.trans cbl) (none b' act.before)
    (swept.shorter le_rfl act.before.le) (fun h => rim (h.wider le_rfl act.before.le))
  let A : Time := pace' j P s (E+1)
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
    change pace' j P s (E+1)+_ = _; ring)) late) fixed₀ (whole A ⟨le_rfl,Ab⟩)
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

theorem Urgent.brim_full_sharp' (q : e.Urgent i v a b) (hP : 2536 ≤ P) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (shape : e.Brim r) (last : t ≤ v+60000000*j.s.high)
    (out : e.heldFlanks r a t) (base : v+51190*j.s.high ≤ s) (few : (e.bare r s).card ≤ E)
    (long : pace' j P s E ≤ t) (none : ∀ k, r.L ≤ k → k < r.R → ¬fell j e.y k s t)
    (clean : j.Swept e.y r s t) (rim : ¬j.RimLate e.y s t) :
    ∀ w ∈ Set.Icc (pace' j P s E) t, ∀ k < j.s.Q, member j.A (Seventeen.baseAt j.A e.y k) w := by
  have first : pace' j P s 0 = s := by simp [pace']
  have low (n : ℕ) : s ≤ pace' j P s n := le_self_add
  have fin (n : ℕ) (hn : n ≤ E) : pace' j P s n ≤ t := (pace'_mono j P s hn).trans long
  have outer (w : Time) (hw : w ∈ Set.Icc (pace' j P s E) t) (k : ℕ) (on : k < j.s.Q) (band : ¬(r.L ≤ k ∧ k < r.R)) :
      member j.A (Seventeen.baseAt j.A e.y k) w :=
    (out k ⟨on,by omega⟩ w ⟨le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
      ((le_self_add.trans base).trans ((low _).trans hw.1)))),hw.2⟩)
  rcases fill_count (e:=e) (r:=r) (E:=E) (pace'_mono j P s) (by rwa [first])
    (fun k lk kr bad => none k lk kr (fell_mono (low 0) long bad)) with ⟨c,hc,same⟩|full
  swap
  · intro w hw k on
    by_cases band : r.L ≤ k ∧ k < r.R
    · exact stays_member (none k band.1 band.2) (low E) hw.1 hw.2 (full k band.1 band.2)
    exact outer w hw k on band
  have seen : e.heldFlanks r a (pace' j P s (c+1)) := fun k o z y =>
    out k o z ⟨y.1,y.2.trans (fin (c+1) (by omega))⟩
  obtain ⟨D,hD⟩ := exists_add_of_le (base.trans (low c))
  have pu : purged j.A (v+45490*j.s.high+D) = pace' j P s c := by
    rw [hD]; change v+45490*j.s.high+D+5700*j.s.high = _; ring
  have ord : pace' j P s c ≤ pace' j P s (c+1) := pace'_mono j P s (Nat.le_succ c)
  have fixed : Support.Fixed j e.y r (pace' j P s c) (pace' j P s (c+1)) := by
    have := q.fixed_by_flanks (u:=v+45490*j.s.high+D) (t:=pace' j P s (c+1)) f init big shape le_self_add
      (by rw [pu]; exact ord) ((fin (c+1) (by omega)).trans last) seen
      (fun k lk kr bad => none k lk kr (fell_mono (by rw [pu]; exact low c)
        (fin (c+1) (by omega)) bad)) (by rw [pu]; exact same)
      (by rw [pu]; exact clean.shorter (low c) (fin (c+1) (by omega)))
    rwa [pu] at this
  have date : v+5654*j.s.high ≤ pace' j P s c :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (base.trans (low c))
  have full := q.brim_no_hole' f shape fixed date (pace'_step j s _ hP)
    ((fin (c+1) (by omega)).trans last)
    (clean.shorter (low c) (fin (c+1) (by omega))) (fun h => rim (h.wider (low c) (fin (c+1) (by omega))))
  have start : pace' j P s c ≤ pace' j P s E := pace'_mono j P s (by omega)
  intro w hw k on
  by_cases band : r.L ≤ k ∧ k < r.R
  · exact stays_member (none k band.1 band.2) (low c) (start.trans hw.1) hw.2 (full k on)
  exact outer w hw k on band

theorem Urgent.brim_worn_sharp' (q : e.Urgent i v a b) (hP : 2536 ≤ P) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (shape : e.Brim r) (last : w ≤ v+60000000*j.s.high)
    (out : e.heldFlanks r a w) (base : v+51190*j.s.high ≤ s) (few : (e.bare r s).card ≤ E)
    (lk : r.L ≤ k) (kr : k < r.R) (bad : e.falls k s w)
    (least : ∀ n z, r.L ≤ n → n < r.R → e.falls n s z → w ≤ z)
    (dry : e.settledDry r s w)
    (long : pace' j P s E+4001*j.s.high ≤ w)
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
  have late : pace' j P s E+2600*j.s.high+1400*j.s.high ≤ b' := by
    have h : pace' j P s E+2600*j.s.high+1400*j.s.high+j.s.high < b'+j.s.high := by
      refine lt_of_le_of_lt (le_trans (le_of_eq ?_) long) act.short
      ring
    exact (lt_of_add_lt_add_right h).le
  obtain ⟨D,hD⟩ := exists_add_of_le late
  let C : Time := pace' j P s E+2600*j.s.high+D
  have cb : C+1400*j.s.high = b' := by rw [hD]; change pace' j P s E+2600*j.s.high+D+_ = _; ring
  have pc : pace' j P s E ≤ C := le_self_add.trans le_self_add
  have sc : s ≤ C := le_self_add.trans pc
  have cbl : C ≤ b' := cb ▸ le_self_add
  have seen : e.heldFlanks r a b' := fun n o z y => out n o z ⟨y.1,y.2.trans act.before.le⟩
  have lb := act.before.le.trans last
  have whole := q.brim_full_sharp' hP f init big shape lb seen base few (pc.trans cbl) (none b' act.before)
    (swept.shorter le_rfl act.before.le) (fun h => rim (h.wider le_rfl act.before.le))
  let A : Time := pace' j P s E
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
    change pace' j P s E+_ = _; ring)) late) fixed₀ (whole A ⟨le_rfl,Ab⟩)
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

theorem Urgent.brim_worn_full' {M : ℕ} (q : e.Urgent i v a b) (hP : 2536 ≤ P) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (shape : e.Brim r) (last : w ≤ v+60000000*j.s.high)
    (out : e.heldFlanks r a w) (base : v+51190*j.s.high ≤ s) (few : (e.bare r s).card ≤ M)
    (lk : r.L ≤ k) (kr : k < r.R) (bad : e.falls k s w)
    (least : ∀ n z, r.L ≤ n → n < r.R → e.falls n s z → w ≤ z)
    (dry : e.settledDry r s w) (long : pace' j P s M+4001*j.s.high ≤ w)
    (swept : j.Swept e.y r s w) (rim : ¬j.RimLate e.y s w) : e.wornFull r v w ∨ e.armed s w k := by
  rcases q.brim_worn_sharp' hP f init big shape last out base few lk kr bad least dry long swept rim with
    ⟨g',c',b',worn,dryc⟩|arm
  swap
  · exact .inr arm
  left
  have h₁ : pace' j P s M+4001*j.s.high < c'+1401*j.s.high :=
    calc pace' j P s M+4001*j.s.high ≤ w := long
      _ < b'+j.s.high := worn.short
      _ = c'+1401*j.s.high := by rw [←worn.long]; ring
  have h₂ : pace' j P s M+1401*j.s.high ≤ pace' j P s M+4001*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have pc : pace' j P s M ≤ c' := (lt_of_add_lt_add_right (h₂.trans_lt h₁)).le
  have cb : c' ≤ b' := worn.long ▸ le_self_add
  have bw := worn.read
  have none (n : ℕ) (ln : r.L ≤ n) (nr : n < r.R) : ¬fell j e.y n s b' := by
    rintro ⟨z,hz,h⟩
    exact absurd (least n z ln nr h) (not_le.mpr (hz.2.trans_lt bw))
  have whole := q.brim_full_sharp' hP f init big shape (bw.le.trans last)
    (fun n o z y => out n o z ⟨y.1,y.2.trans bw.le⟩) base few (pc.trans cb) none
    (swept.shorter le_rfl bw.le) (fun h => rim (h.wider le_rfl bw.le))
  have sp : s ≤ pace' j P s M := le_self_add
  have far : s+2000*j.s.high ≤ w :=
    (add_le_add sp (mul_le_mul_of_nonneg_right (by norm_num) zero_le)).trans long
  exact ⟨s,g',c',b',k,⟨base,far,worn,bad,least,fun z hz n ln nr bad => dryc z hz n ln nr ⟨bad.1.1,bad.1.2,.inl bad.2⟩⟩,whole c' ⟨pc,cb⟩⟩

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
