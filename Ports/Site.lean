module

public import Ports.Row
public import Finish.Near
public import Gacs.Paper.Frontier.ShelterSafe
public import Gacs.Paper.Frontier.CurtainPriorStand
public import Gacs.Paper.Frontier.CurtainPitch

/-! CLAUDE_1, 23 December 2026. §§17.2, 19.7, 20.2. The row of a struck window in the form `Verdict.Struck` asks for: one
stretch without damage before the strike and one after repair, columns that live all the time, and ages that stay within
less than two row lengths around the strike. Nothing here depends on the receiver's program. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow}
    {i k n : ℕ} {t σ s a b w u v lo hi m : Time}

/-- A stretch of the window with no hit nearby: the row is whole and its clocks run. -/
theorem Ascent.calm (z : Ascent e i σ) (room : 400000000 ≤ j.s.plan.R) (ua : e.u ≤ a) (bσ : b ≤ σ)
    (dry : ¬risk e a b) : j.RimStrip e.y a b i ∧ ∀ u ∈ Set.Icc a b, members j.r j.h e.y u := by
  have late := bσ.trans z.date.2
  have outside (w : Time) (hit : smudge j.s j.L j.h e.y e.a w)
      (high : w ≤ b+3*j.s.high) : w+60000000*j.s.high < a :=
    lt_of_not_ge fun h => dry ⟨w,hit,high,h⟩
  have none (w : Time) (low : a < w+4*j.s.high) (high : w ≤ b+3*j.s.high)
      (hit : smudge j.s j.L j.h e.y e.a w) : False :=
    (outside w hit high).not_ge (low.le.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 60000000) zero_le) w))
  have full (u : Time) (d : u ∈ Set.Icc a b) : members j.r j.h e.y u := by
    by_contra bad
    obtain ⟨w,h,upper,lower⟩ := (z.measured u ⟨ua.trans d.1,d.2.trans bσ⟩).2.2 bad
    exact dry ⟨w,h.2,upper.trans (add_le_add_left d.2 _),d.1.trans lower⟩
  have data := e.watch_clear (a:=a) (b:=b) (ua.trans le_self_add) late none
  have rim : j.rimClear e.y a b := by
    rintro y ⟨k,on,near⟩ v lo hi
    apply Fourteen.cover
    rintro w low high ⟨z,side,bad⟩
    change v < w+4*j.s.high at low
    change w ≤ v+3*j.s.high at high
    have edge : 25*|y-Nineteen.place j.s e.y k| ≤ (j.s.next.B:ℤ) := by
      rw [(limits j.s).1,Nat.cast_mul]
      have size : (25:ℤ) ≤ j.s.Q := by have := (stages j.s).1;omega
      exact mul_le_mul (by omega) near (abs_nonneg _) (by omega)
    have close : |z-y| ≤ 5*(j.s.B:ℤ) := by
      rw [Ten.in_I] at side
      simp only [ite_true,show j.M.B = j.s.B from rfl] at side
      rw [abs_eq_max_neg]
      omega
    have lower := (le_self_add.trans lo.le).trans_lt low
    have upper := high.trans (add_le_add_left hi _)
    exact none w lower upper ⟨z,test_band on edge close,⟨e.early w
      ((ua.trans_lt lower).trans_le (by gcongr;norm_num)),
      upper.trans ((add_le_add_left late _).trans e.stop)⟩,bad⟩
  exact ⟨⟨Gap15.affordable room,z.core.inner,rim,data,fun u d _ => full u d,
    fun u d => (z.young u ⟨ua.trans d.1,d.2.trans_le bσ⟩).below⟩,full⟩

/-- A column whose surroundings no hit reaches lives up to the summit. -/
theorem Ascent.carry (z : Ascent e i σ) (room : 400000000 ≤ j.s.plan.R) (cap : captures j.r j.h e.y e.u)
    (mid : Stage.inside j.s k Curtain.radius) (safe : j.cleanStrip e.y k Curtain.radius e.u e.v) :
    Curtain.carries e k e.u σ := by
  have band := fun v d => Curtain.priorStand z room mid safe cap (v:=v) d
  obtain ⟨life,free⟩ := Stage.patch_ready (mid.smaller (by decide))
    (safe.sub (by decide) le_rfl z.date.2) z.date.1 (fun v d => (band v d).1)
  exact ⟨life,fun v d => (band v ⟨d.1,d.2.le⟩).2 d.2,free⟩

/-- One place where columns can fail, apart from the two ends of the row. -/
theorem Ascent.carriers (z : Ascent e i σ) (room : 400000000 ≤ j.s.plan.R) (cap : captures j.r j.h e.y e.u) :
    ∃ p : ℕ, ∀ k, Stage.inside j.s k Curtain.radius →
      (k+Curtain.radius < p ∨ p+59+Curtain.radius < k) → Curtain.carries e k e.u σ := by
  obtain ⟨p,all⟩ := Curtain.cover e
  refine ⟨p,fun k mid far => z.carry room cap mid fun n near w date => ?_⟩
  by_contra bad
  have b := all n ⟨(around.inner mid near).2.trans' (Nat.lt_succ_self n),w,date,bad⟩
  have x : around k Curtain.radius n := near
  unfold Stage.around at x
  omega

/-- Columns that fail, away from the ends, are close together. -/
theorem Ascent.close_failures (z : Ascent e i σ) (room : 400000000 ≤ j.s.plan.R) (cap : captures j.r j.h e.y e.u)
    {k l : ℕ} (hk : Stage.inside j.s k Curtain.radius) (hl : Stage.inside j.s l Curtain.radius)
    (bk : ¬Curtain.carries e k e.u σ) (bl : ¬Curtain.carries e l e.u σ) : k ≤ l+(2*Curtain.radius+59) := by
  obtain ⟨p,all⟩ := z.carriers room cap
  have a : ¬(k+Curtain.radius < p ∨ p+59+Curtain.radius < k) := fun h => bk (all k hk h)
  have b : ¬(l+Curtain.radius < p ∨ p+59+Curtain.radius < l) := fun h => bl (all l hl h)
  omega

/-- Near every column there is one that lives. -/
theorem Ascent.near_carrier (z : Ascent e i σ) (room : 400000000 ≤ j.s.plan.R) (cap : captures j.r j.h e.y e.u)
    (wide : 1000*(Curtain.radius+1000) ≤ j.s.Q) (on : k < j.s.Q) :
    ∃ l < j.s.Q, Curtain.carries e l e.u σ ∧ k ≤ l+(4*Curtain.radius+200) ∧ l ≤ k+(4*Curtain.radius+200) := by
  obtain ⟨p,all⟩ := z.carriers room cap
  have pick : ∃ l, Stage.inside j.s l Curtain.radius ∧ (l+Curtain.radius < p ∨ p+59+Curtain.radius < l) ∧
      k ≤ l+(4*Curtain.radius+200) ∧ l ≤ k+(4*Curtain.radius+200) := by
    unfold Stage.inside
    generalize Curtain.radius = R at *
    by_cases half : 2*k ≤ j.s.Q
    · obtain ⟨x,hx⟩ : ∃ x, x = max k (R+1) := ⟨_,rfl⟩
      by_cases far : x+R < p ∨ p+59+R < x
      · exact ⟨x,by omega,far,by omega,by omega⟩
      exact ⟨x+2*R+60,by omega,by omega,by omega,by omega⟩
    obtain ⟨x,hx⟩ : ∃ x, x = min k (j.s.Q-R-2) := ⟨_,rfl⟩
    by_cases far : x+R < p ∨ p+59+R < x
    · exact ⟨x,by omega,far,by omega,by omega⟩
    exact ⟨x-2*R-60,by omega,by omega,by omega,by omega⟩
  obtain ⟨l,mid,far,c,d⟩ := pick
  exact ⟨l,Nat.lt_of_succ_lt (around.inner mid ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩).2,all l mid far,c,d⟩

/-- All ages of a whole row lie within one row length. -/
theorem level (row : members j.r j.h e.y t) (pos : 0 < j.s.Q) :
    ∃ m, ∀ i < j.s.Q, m ≤ heightAt j e.y i t ∧ heightAt j e.y i t ≤ m+j.s.Q := by
  obtain ⟨k,hk,least⟩ := Finset.exists_min_image (Finset.range j.s.Q) (fun i => heightAt j e.y i t)
    ⟨0,Finset.mem_range.mpr pos⟩
  have ok := Finset.mem_range.mp hk
  exact ⟨heightAt j e.y k t,fun i on => ⟨least i (Finset.mem_range.mpr on),
    pitch_distance (n:=j.s.Q) row.2.1 ok i on (by omega) (by omega)⟩⟩

/-- **The history of a living cell is a chain of calls.** -/
theorem strand_run {x : ℤ} {I : Set Time} {M : j.L.S → Memory} {call : Time → Time → Prop}
    (low : ∀ t ∈ I, m ≤ t) (conv : ∀ t ∈ I, ∀ s, m ≤ s → s ≤ t → s ∈ I)
    (run : ∀ t ∈ I, MemberRun j.A x m t) (cut : ∀ t ∈ I, Ballot.ageAt j x t < j.s.U-1)
    (mono : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → Ballot.ageAt j x s ≤ Ballot.ageAt j x t)
    (calls : ∀ u v, PhysicalRead j.A x u v → v ∈ I → m < v → call u v) :
    Verdict.Strand I (Ballot.ageAt j x) (fun t => M (j.h x t)) call := by
  refine ⟨mono,?_⟩
  intro P s t hs ht st base next
  have span := (run t ht).during (low s hs) st le_rfl
  obtain ⟨grid⟩ := PairGrid.build j.ground.regular.finite x x st
  have inI {n : ℕ} (le : n ≤ grid.n) : grid.date n ∈ I :=
    conv t ht _ ((low s hs).trans (grid.point le).1) (grid.point le).2.1
  have ok : ∀ n ≤ grid.n, P (Ballot.ageAt j x (grid.date n)) (M (j.h x (grid.date n))) := by
    intro n
    induction n with
    | zero => intro _; rw [grid.first]; exact base
    | succ n ih =>
      intro lt
      have le := Nat.le_of_succ_le lt
      specialize ih le
      by_cases same : j.h x (grid.date (n+1)) = j.h x (grid.date n)
      · unfold Ballot.ageAt at ih ⊢
        rw [same]; exact ih
      have up := (ordinary_upper (j.pin_step span grid lt)).resolve_right
        (fun rev => (cut _ (inI lt)).ne rev.2)
      obtain ⟨q,call,held⟩ := PairGrid.active (A:=j.A) grid span lt same
      have eq : j.h x q = j.h x (grid.date n) := held
      have age : Ballot.ageAt j x q = Ballot.ageAt j x (grid.date n) := by unfold Ballot.ageAt; rw [eq]
      have step := grid.strict _ _ (Nat.lt_succ_self n) lt
      have start := low _ (inI le)
      refine next q _ ?_ (inI lt) (calls q _ call (inI lt) (start.trans_lt step)) ?_ ?_ ?_
      · by_cases late : m ≤ q
        · exact .inl (conv _ (inI lt) q late call.before.le)
        refine .inr fun r hr => ?_
        have first : j.h x m = j.h x q := call.held m (not_le.mp late).le (start.trans_lt step)
        have : Ballot.ageAt j x q = Ballot.ageAt j x m := by unfold Ballot.ageAt; rw [first]
        rw [this]
        exact mono m (conv t ht m le_rfl (low t ht)) r hr (low r hr)
      · rw [age]; exact mono _ (inI le) _ (inI lt) step.le
      · rw [age]; exact up
      rw [age]
      rw [eq]; exact ih
  have final := ok grid.n le_rfl
  rwa [grid.last] at final

/-- What `Verdict.Struck` asks of dates, ages and histories. `row` and the two strips say how the row looks on the
undamaged dates. -/
structure Site (e : j.RecoveryWindow) (σ : Time) (i : ℕ) (M : j.L.S → Memory) (lo hi : Time) where
  b : Time
  c : Time
  a : ℕ
  w : ℕ
  small : w < 2*j.s.Q
  order : lo ≤ c
  past : ∀ t ∈ Set.Icc lo hi, t < b → j.RimStrip e.y e.u t i
  base : Time
  begun : e.u ≤ base ∧ base+3000*j.s.high ≤ c
  next : ∀ t ∈ Set.Icc lo hi, c ≤ t → j.RimStrip e.y base t i
  before : ∀ k < j.s.Q, ∀ t ∈ Set.Icc lo hi, t < b → heightAt j e.y k t ≤ a+w
  during : ∀ k < j.s.Q, Curtain.carries e k e.u σ → ∀ t ∈ Set.Icc lo hi,
    (b ≤ t → a ≤ heightAt j e.y k t) ∧ (t < c → heightAt j e.y k t ≤ a+w)
  after : ∀ k < j.s.Q, ∀ t ∈ Set.Icc c hi, a ≤ heightAt j e.y k t
  heal : ∀ k < j.s.Q, c ≤ hi → heightAt j e.y k c ≤ a+w

/-- Calls of one column that end on dates where the column is known to be sound. -/
def Site.call {M : j.L.S → Memory} (S : Site e σ i M lo hi) (k : ℕ) (u v : Time) : Prop :=
  k < j.s.Q ∧ PhysicalRead j.A (point j e.y k) u v ∧ v ∈ Set.Icc lo hi ∧ lo < v ∧
    (Curtain.carries e k e.u σ ∨ v < S.b ∨ S.c ≤ v)

/-- The history of a column on a stretch covered by strips. -/
theorem strand_strip {I : Set Time} {M : j.L.S → Memory} {call : Time → Time → Prop} (on : k < j.s.Q)
    (late : a+3000*j.s.high ≤ m) (low : ∀ t ∈ I, m ≤ t) (conv : ∀ t ∈ I, ∀ s, m ≤ s → s ≤ t → s ∈ I)
    (strip : ∀ t ∈ I, j.RimStrip e.y a t i)
    (calls : ∀ u v, PhysicalRead j.A (point j e.y k) u v → v ∈ I → m < v → call u v) :
    Verdict.Strand I (heightAt j e.y k) (fun t => M (j.h (point j e.y k) t)) call := by
  have am : a ≤ m := le_self_add.trans late
  have time (t) (ht : t ∈ I) : a+j.s.high ≤ t := by
    refine (le_trans (add_le_add_right ?_ a) late).trans (low t ht)
    simpa using (mul_le_mul_of_nonneg_right (by norm_num : (1:Time) ≤ 3000) zero_le : 1*j.s.high ≤ _)
  refine strand_run (x:=point j e.y k) (m:=m) low conv ?_ ?_ ?_ calls
  · intro t ht
    exact (Ballot.column (strip t ht) on (time t ht)).during am (low t ht) le_rfl
  · intro t ht
    exact Ballot.notCut (strip t ht) on (time t ht) t ⟨am.trans (low t ht),le_rfl⟩
  intro s hs t ht st
  refine (strip t ht).monotone on ?_ st le_rfl
  refine (le_trans ?_ late).trans (low s hs)
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

/-- The history of a column that lives. -/
theorem strand_carry {M : j.L.S → Memory} {call : Time → Time → Prop} (c : Curtain.carries e k e.u σ)
    (warm : j.pinTime e.u Twelve.reach ≤ lo) (top : hi < σ)
    (calls : ∀ u v, PhysicalRead j.A (point j e.y k) u v → v ∈ Set.Icc lo hi → lo < v → call u v) :
    Verdict.Strand (Set.Icc lo hi) (heightAt j e.y k) (fun t => M (j.h (point j e.y k) t)) call := by
  have start : e.u ≤ lo := le_self_add.trans warm
  refine strand_run (x:=point j e.y k) (m:=lo) (fun _ h => h.1) (fun t ht s ls st => ⟨ls,st.trans ht.2⟩) ?_ ?_ ?_ calls
  · intro t ht
    exact c.1.during start ht.1 (ht.2.trans top.le)
  · intro t ht
    exact c.2.1 t ⟨start.trans ht.1,ht.2.trans_lt top⟩
  intro s hs t ht st
  exact Curtain.clock c (warm.trans hs.1) st (ht.2.trans top.le)

section Build
variable {M : j.L.S → Memory} (S : Site e σ i M lo hi)

theorem Site.own (warm : j.pinTime e.u Twelve.reach ≤ lo) (top : hi < σ) (on : k < j.s.Q)
    (c : Curtain.carries e k e.u σ) :
    Verdict.Strand (Set.Icc lo hi) (heightAt j e.y k) (fun t => M (j.h (point j e.y k) t)) (S.call k) :=
  strand_carry c warm top fun _ _ r d l => ⟨on,r,d,l,.inl c⟩

theorem Site.first (warm : e.u+3000*j.s.high ≤ lo) (on : k < j.s.Q) :
    Verdict.Strand (Set.Ico lo S.b ∩ Set.Icc lo hi) (heightAt j e.y k) (fun t => M (j.h (point j e.y k) t)) (S.call k) :=
  strand_strip (m:=lo) on warm (fun _ h => h.2.1)
    (fun _ ht _ ls st => ⟨⟨ls,st.trans_lt ht.1.2⟩,ls,st.trans ht.2.2⟩)
    (fun t ht => S.past t ht.2 ht.1.2) fun _ _ r d l => ⟨on,r,d.2,l,.inr (.inl d.1.2)⟩

theorem Site.last (on : k < j.s.Q) :
    Verdict.Strand (Set.Icc S.c hi) (heightAt j e.y k) (fun t => M (j.h (point j e.y k) t)) (S.call k) :=
  strand_strip (m:=S.c) on S.begun.2 (fun _ h => h.1) (fun _ ht _ ls st => ⟨ls,st.trans ht.2⟩)
    (fun t ht => S.next t ⟨S.order.trans ht.1,ht.2⟩ ht.1)
    fun _ _ r d l => ⟨on,r,⟨S.order.trans d.1,d.2⟩,S.order.trans_lt l,.inr (.inr d.1)⟩

/-- The row is whole on undamaged dates. -/
theorem Site.whole (start : e.u ≤ lo) (d : t ∈ Set.Icc lo hi) (out : t < S.b ∨ S.c ≤ t) :
    members j.r j.h e.y t := by
  rcases out with h|h
  · exact (S.past t d h).rows t ⟨start.trans d.1,le_rfl⟩
  exact (S.next t d h).rows t ⟨(le_self_add.trans S.begun.2).trans h,le_rfl⟩

theorem Site.near (start : e.u ≤ lo) (on : k+1 < j.s.Q) (d : t ∈ Set.Icc lo hi) (out : t < S.b ∨ S.c ≤ t) :
    heightAt j e.y k t ≤ heightAt j e.y (k+1) t+1 ∧ heightAt j e.y (k+1) t ≤ heightAt j e.y k t+1 := by
  have row := S.whole start d out
  exact ⟨pitch_distance (n:=1) row.2.1 on k (Nat.lt_of_succ_lt on) (by omega) (by omega),
    pitch_distance (n:=1) row.2.1 (Nat.lt_of_succ_lt on) (k+1) on (by omega) (by omega)⟩

end Build

theorem risk_sub {b' : Time} (h : risk e a b) (le : b ≤ b') : risk e a b' := by
  obtain ⟨w,x,p,q⟩ := h
  exact ⟨w,x,p.trans (add_le_add_left le _),q⟩

/-- No hit near the stretch. -/
def Ascent.siteCalm (z : Ascent e i σ) (room : 400000000 ≤ j.s.plan.R) (M : j.L.S → Memory) (lh : lo ≤ hi) (top : hi < σ)
    (from' : e.u ≤ a) (gap : a+3000*j.s.high ≤ lo) (dry : ¬risk e a hi) : Site e σ i M lo hi := by
  have strip (t) (ht : t ∈ Set.Icc lo hi) : j.RimStrip e.y a t i :=
    (z.calm room from' (ht.2.trans top.le) fun h => dry (risk_sub h ht.2)).1
  have al : a ≤ lo := le_self_add.trans gap
  have pos : 0 < j.s.Q := by have := z.core.size; omega
  have lv := level ((strip lo ⟨le_rfl,lh⟩).rows lo ⟨al,le_rfl⟩) pos
  exact
    { b := lo, c := lo, a := lv.choose, w := j.s.Q
      small := by omega
      order := le_rfl
      past := fun t ht h => absurd h (not_lt.mpr ht.1)
      base := a
      begun := ⟨from',gap⟩
      next := fun t ht _ => strip t ht
      before := fun k on t ht h => absurd h (not_lt.mpr ht.1)
      during := fun k on _ t ht => ⟨fun _ => (lv.choose_spec k on).1.trans ((strip t ht).monotone on
        ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans gap) ht.1 le_rfl),
        fun h => absurd h (not_lt.mpr ht.1)⟩
      after := fun k on t ht => (lv.choose_spec k on).1.trans ((strip t ht).monotone on
        ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans gap) ht.1 le_rfl)
      heal := fun k on _ => (lv.choose_spec k on).2 }

/-- The stretch around a hit. `v` is the date of one hit, `a` a date 21 dwells earlier. -/
def Ascent.siteHit (z : Ascent e i σ) (room : 400000000 ≤ j.s.plan.R) (cap : captures j.r j.h e.y e.u)
    (wide : 1000*(Curtain.radius+1000) ≤ j.s.Q) (M : j.L.S → Memory) (top : hi < σ)
    (warm : e.u+3000*j.s.high ≤ lo) (hot : e.u+3000*j.s.high ≤ a) (eq : a+21*j.s.high = v)
    (hit : smudge j.s j.L j.h e.y e.a v) (soon : v ≤ hi+3*j.s.high) (recent : lo ≤ v+60004000*j.s.high) :
    Site e σ i M lo hi := by
  have pos : 0 < (j.s.high:ℝ) := NNReal.coe_pos.mpr (j.M.P.pos.trans_le j.M.P.ordered)
  have near {w : Time} (h : smudge j.s j.L j.h e.y e.a w) : w < v+15*j.s.high ∧ v < w+15*j.s.high := by
    have x := abs_lt.mp (Twenty.brief j.r j.h e.guarded h hit)
    constructor <;> (rify; linarith only [x.1,x.2])
  have ua : e.u ≤ a := le_self_add.trans hot
  have ahi : a ≤ hi := by rify at soon eq ⊢; linarith only [soon,eq,pos]
  have quiet : ¬risk e e.u a := by
    rintro ⟨w,h,p,_⟩
    have := (near h).2
    rify at this p eq; linarith only [this,p,eq,pos]
  have early (t) (h : t ≤ a) (ut : e.u ≤ t) : j.RimStrip e.y e.u t i :=
    (z.calm room le_rfl (h.trans (ahi.trans top.le)) fun r => quiet (risk_sub r h)).1
  have late (t) (h : t ≤ hi) : j.RimStrip e.y (v+60000020*j.s.high) t i := by
    refine (z.calm room (ua.trans ?_) (h.trans top.le) ?_).1
    · rify at eq ⊢; linarith only [eq,pos]
    rintro ⟨w,h,_,p⟩
    have := (near h).1
    rify at this p; linarith only [this,p,pos]
  have cool : EarlyStrip.margin j e.u ≤ e.u+3000*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have pin : j.pinTime e.u Twelve.reach ≤ e.u+3000*j.s.high := by
    rw [j.pin_cost]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have qpos : 0 < j.s.Q := by have := z.core.size; omega
  have lv := level ((early a le_rfl ua).rows a ⟨ua,le_rfl⟩) qpos
  let m := lv.choose
  have ground := lv.choose_spec
  let L := 4*Curtain.radius+200
  have rise (k) (on : k < j.s.Q) (c : Curtain.carries e k e.u σ) (t) (at' : a ≤ t) (th : t ≤ hi) :
      m ≤ heightAt j e.y k t := (ground k on).1.trans (Curtain.clock c (pin.trans hot) at' (th.trans top.le))
  have cap' (k) (on : k < j.s.Q) (c : Curtain.carries e k e.u σ) (t) (lt : lo ≤ t) (th : t ≤ hi)
      (tc : t ≤ v+60004000*j.s.high) : heightAt j e.y k t ≤ m+j.s.Q+122000002 := by
    rcases le_total t a with h|h
    · exact ((Curtain.clock c ((pin.trans warm).trans lt) h (ahi.trans top.le)).trans (ground k on).2).trans (Nat.le_add_right _ _)
    have drift := j.body_drift (n:=61000000) (c.1.during ua h (th.trans top.le)) (by
        rify at eq tc ⊢; linarith only [eq,tc,pos])
      (fun w d => c.2.1 w ⟨ua.trans d.1,(d.2.trans th).trans_lt top⟩)
    change heightAt j e.y k t ≤ heightAt j e.y k a+2*61000000+2 at drift
    have := (ground k on).2
    omega
  have gap : v+60000020*j.s.high+3000*j.s.high ≤ v+60004000*j.s.high := by rify; linarith only [pos]
  have back : v+60000020*j.s.high ≤ v+60004000*j.s.high := le_self_add.trans gap
  exact
    { b := a, c := v+60004000*j.s.high, a := m-L, w := j.s.Q+122000002+2*L
      small := by
        have : 1000000000 ≤ Curtain.radius := Nat.le_add_left _ _
        omega
      order := recent
      past := fun t ht h => early t h.le ((le_self_add.trans warm).trans ht.1)
      base := v+60000020*j.s.high
      begun := ⟨ua.trans (by rify at eq ⊢; linarith only [eq,pos]),gap⟩
      next := fun t ht _ => late t ht.2
      before := fun k on t ht h => by
        have up := (early a le_rfl ua).monotone (v:=a) on (cool.trans (warm.trans ht.1)) h.le le_rfl
        change heightAt j e.y k t ≤ heightAt j e.y k a at up
        have := (ground k on).2
        change _ ≤ m+j.s.Q at this
        omega
      during := fun k on c t ht => ⟨fun h => (Nat.sub_le _ _).trans (rise k on c t h ht.2),fun h => by
        have := cap' k on c t ht.1 ht.2 h.le
        omega⟩
      after := fun k on t ht => by
        obtain ⟨l,hl,c,kl,lk⟩ := z.near_carrier room cap wide on
        have strip := late t ht.2
        have row := strip.rows (v+60004000*j.s.high) ⟨back,ht.1⟩
        have up := strip.monotone on (t:=v+60004000*j.s.high) ((add_le_add_right
          (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans gap) ht.1 le_rfl
        change heightAt j e.y k _ ≤ heightAt j e.y k t at up
        have dist : heightAt j e.y l _ ≤ heightAt j e.y k _+L := pitch_distance (n:=L) row.2.1 on l hl kl lk
        have low := rise l hl c _ (by rify at eq ⊢; linarith only [eq,pos]) (ht.1.trans ht.2)
        omega
      heal := fun k on h => by
        obtain ⟨l,hl,c,kl,lk⟩ := z.near_carrier room cap wide on
        have row := (late _ h).rows (v+60004000*j.s.high) ⟨back,le_rfl⟩
        have dist : heightAt j e.y k _ ≤ heightAt j e.y l _+L := pitch_distance (n:=L) row.2.1 hl k on lk kl
        have := cap' l hl c _ recent h le_rfl
        omega }

/-- **Every stretch of a struck window that starts well after the capture and ends before the summit is a `Site`.** -/
theorem Ascent.site (z : Ascent e i σ) (room : 400000000 ≤ j.s.plan.R) (cap : captures j.r j.h e.y e.u)
    (wide : 1000*(Curtain.radius+1000) ≤ j.s.Q) (M : j.L.S → Memory) (lh : lo ≤ hi) (top : hi < σ)
    (warm : e.u+62000000*j.s.high ≤ lo) : Nonempty (Site e σ i M lo hi) := by
  have pos : 0 < (j.s.high:ℝ) := NNReal.coe_pos.mpr (j.M.P.pos.trans_le j.M.P.ordered)
  have start : 0 ≤ (e.u:ℝ) := NNReal.coe_nonneg _
  by_cases hit : ∃ v, smudge j.s j.L j.h e.y e.a v ∧ v ≤ hi+3*j.s.high ∧ lo ≤ v+60004000*j.s.high
  · obtain ⟨v,h,soon,recent⟩ := hit
    obtain ⟨a,eq⟩ : ∃ a, a+21*j.s.high = v := ⟨v-21*j.s.high,tsub_add_cancel_of_le (by
      rify at warm recent ⊢; linarith only [warm,recent,pos,start])⟩
    exact ⟨z.siteHit room cap wide M top (by rify at warm ⊢; linarith only [warm,pos])
      (by rify at warm recent eq ⊢; linarith only [warm,recent,eq,pos]) eq h soon recent⟩
  obtain ⟨a,eq⟩ : ∃ a, a+4000*j.s.high = lo := ⟨lo-4000*j.s.high,tsub_add_cancel_of_le (by
    rify at warm ⊢; linarith only [warm,pos,start])⟩
  refine ⟨z.siteCalm room M lh top (a:=a) (by rify at warm eq ⊢; linarith only [warm,eq,pos])
    (by rify at eq ⊢; linarith only [eq,pos]) ?_⟩
  rintro ⟨v,h,soon,recent⟩
  exact hit ⟨v,h,soon,by rify at recent eq ⊢; linarith only [recent,eq,pos]⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Ascent.calm
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Ascent.near_carrier
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.strand_run
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Ascent.site
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Site.own
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Site.first
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Site.last
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Site.near
