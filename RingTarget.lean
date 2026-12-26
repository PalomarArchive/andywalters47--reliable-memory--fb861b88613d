module

public import RingStrips
public import RingShift
public import RingEnd
public import FullStatement

/-! Theorem 3.1 on the line and on every large ring, for the wide noise class,
from the same open premise as the line. Nothing new is asked of the machine. -/

@[expose] public section

namespace Gacs.Paper.RingTarget

open MeasureTheory Eleven SelfOrg Lift21
open Seven.Ring (unroll unroll_meas narrow_of_width price price_ae)
open Strong.Full (ring h0 RingAccurate RemembersAll FullTarget)
open RingEnd (W)
open RingStrips (fundedOn all_spent)
open RingShift (carry scars_repeat germ_repeats)
open scoped Classical ENNReal
noncomputable section

set_option linter.unusedSectionVars false

section Prices
variable {b : Bottom} {c : ℝ} (m : Trial b c) {N : ℕ} [NeZero N]
  {μ : Measure (Strong.Path (ZMod N) (b.q+1))} [IsProbabilityMeasure μ]
  (r : Seven.Wide.Obeys (Seven.Ring.ring N) m.matrix μ)
include r

theorem ring_real {D : Set (Sample b)} {p : ℝ} (hp : 0 ≤ p)
    (h : μ (unroll ⁻¹' D) ≤ ENNReal.ofReal p) : μ.real (unroll ⁻¹' D) ≤ p :=
  ENNReal.toReal_le_of_le_ofReal hp h

/-- One strip that fits on the ring. -/
theorem strip_price {u : Image b} {n : ℕ} (fits : W*B b.plan.R n ≤ N)
    (h : fundedOn m (μ.map unroll) u n) (a : ℤ) :
    μ.real (unroll ⁻¹' poor m u n a) ≤ Adaptive.sigma (rate c b.plan) (n+1) := by
  refine ring_real m r (by unfold Adaptive.sigma; positivity) (price_ae r (h a) (a := a-span b.plan n) ?_)
  rintro z ⟨l,g⟩
  refine ⟨l,g.trans_le ?_⟩
  have : (W:ℤ)*B b.plan.R n ≤ N := by exact_mod_cast fits
  unfold W at this
  push_cast at this
  unfold span
  linarith

/-- One damage window that fits on the ring. -/
theorem hit_price (n : ℕ) (fits : W*B b.plan.R n ≤ N) (u : Ten.Point) :
    μ.real (unroll ⁻¹' Ten.hits (Eleven.size b.plan.large n) (scars b n) u) ≤
      m.ratio * error b.plan.R m.η n := by
  have obs := Ten.startup_obs (scales b.plan.large) b.tr n
  refine ring_real m r (mul_nonneg m.ratio_pos.le (positive b.plan.large m.pos n).1.le)
    (price r (m.scaled n u) (obs.measurable u) (narrow_of_width (a := u.1-6*(B b.plan.R n:ℤ)) ?_))
  rintro ⟨x,t⟩ ⟨ins,_⟩
  have ⟨left,right⟩ := Ten.spanMargin.old (show Ten.spanMargin (B b.plan.R n) u.1 x from ins)
  have : (W:ℤ)*B b.plan.R n ≤ N := by exact_mod_cast fits
  have w : (13:ℤ) ≤ W := by norm_num [W,C₁,C₂,Twelve.span₀]
  have k := mul_le_mul_of_nonneg_right w (show (0:ℤ) ≤ B b.plan.R n by positivity)
  dsimp only
  exact ⟨left,by linarith⟩

theorem box_price (n : ℕ) (fits : W*B b.plan.R n ≤ N) (a : ℤ) (t X Y : ℕ) :
    μ.real (unroll ⁻¹' rectangle b n a t X Y) ≤
      (↑(X*Y:ℕ):ℝ) * (m.ratio * error b.plan.R m.η n) := by
  unfold rectangle
  simp only [Set.preimage_iUnion]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  let I := Finset.range X ×ˢ Finset.range Y
  have eq : I.card = X*Y := by simp [I]
  rw [← eq,← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ (fun _ _ => hit_price m r n fits _)

theorem loss_price (n : ℕ) (fits : W*B b.plan.R n ≤ N) (a : ℤ) (t X Y : ℕ)
    (d : (↑(X*Y:ℕ):ℝ) ≤ toll b.plan n) :
    μ.real (unroll ⁻¹' rectangle b n a t X Y) ≤ m.ratio * SelfOrg.loss b.plan m.η n := by
  unfold SelfOrg.loss
  rw [mul_left_comm]
  exact (box_price m r n fits a t X Y).trans (mul_le_mul_of_nonneg_right d
    (mul_nonneg m.ratio_pos.le (positive b.plan.large m.pos n).1.le))
end Prices

section Path
variable {N : ℕ} {q : ℕ}
theorem unroll_repeats (w : Strong.Path (ZMod N) q) (k : ℤ) : carry (N*k) (unroll w) = unroll w := by
  funext n x
  simp [carry,unroll,Seven.Ring.lift]
end Path

section Accuracy
variable {b : Bottom} {c : ℝ} (m : Trial b c) (o : Nineteen.Scheme b) {N : ℕ} [NeZero N]
  {μ : Measure (Strong.Path (ZMod N) (b.q+1))} [IsProbabilityMeasure μ]
  (r : Seven.Wide.Obeys (Seven.Ring.ring N) m.matrix μ)

abbrev img (o : Nineteen.Scheme b) : Image b := shown (Nineteen.scheme o)

/-- What the proof needs from the machine, for one ring law. -/
structure Ready' (μ : Measure (Strong.Path (ZMod N) (b.q+1))) : Prop where
  laws : ∀ᵐ w ∂μ, ColorLaws (img o) (unroll w)
  strips : ∀ j, fundedOn m (μ.map unroll) (img o) j

variable {m o}
include r

/-- The four estimates of §21.4 at every level that fits. -/
theorem below (g : Ready' m o μ) {n t : ℕ} (x : ℤ) (cut : Cutoff b.plan n t) :
    (μ.real (unroll ⁻¹' (wrong b m.msg x t ∩ F m (img o) x t 0)) ≤ m.ratio * SelfOrg.loss b.plan m.η 0 ∨
      ¬ W*B b.plan.R 0 ≤ N) ∧
    ∀ j < n, W*B b.plan.R j ≤ N →
      μ.real (unroll ⁻¹' (F m (img o) x t (j+1)) \ unroll ⁻¹' (F m (img o) x t j)) ≤
        m.ratio * SelfOrg.loss b.plan m.η j := by
  constructor
  · by_cases f : W*B b.plan.R 0 ≤ N
    · left
      have p := (positive b.plan.large m.pos 0).1
      refine (measureReal_mono (Set.preimage_mono fun _ e => read_at m (img o) e)).trans
        ((hit_price m r 0 f (Ten.point x t)).trans
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left p.le (funded_read b.plan 0)) m.ratio_pos.le))
    · exact Or.inr f
  · intro j l f
    have v := sizes b.plan j
    refine le_trans ?_ (loss_price m r j f (smallLeft b.plan j x)
      (observe b.plan j t+6*upper b.plan.R (j+1)) ((2*girth+1)*Q b.plan.R j) (lag b.plan j)
      (funded_box b.plan j v.2.2.2.1 v.2.2.2.2.1))
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (g.laws.mono ?_))
    intro w z e
    exact SelfOrg.trickles m (img o) (x := x) cut l (z j m.msg).2 e

/-- Times whose last level fits: the same bound as on the line. -/
theorem early (g : Ready' m o μ) (hc : 1 < c) (hf : Ready b.plan) {ε : ℝ} (p : 0 < ε)
    (e : ε ≤ (limit c b.plan)^2) (hη : m.η = limit c b.plan) (hr : m.ratio = ε/(limit c b.plan)^2)
    {n t : ℕ} (x : ℤ) (cut : Cutoff b.plan n t) (fits : ∀ j ≤ n, W*B b.plan.R j ≤ N) :
    μ.real (unroll ⁻¹' wrong b m.msg x t) <
      (t:ℝ)^(-c) + (2*constant c b.plan/limit c b.plan)*ε := by
  obtain ⟨a,s⟩ := below r g x cut
  have a := a.resolve_right (not_not.mpr (fits 0 (Nat.zero_le n)))
  have v := sizes b.plan n
  refine accuracy μ b.plan c n hc hf p e cut (F := fun j => unroll ⁻¹' F m (img o) x t j)
    (Y := unroll ⁻¹' Y m (img o) n x) ⟨?_,?_,?_,?_⟩
  · simpa only [hη,hr,Set.preimage_inter] using a
  · intro j l
    simpa only [hη,hr] using s j l (fits j l.le)
  · rw [← Set.preimage_compl]
    refine (measureReal_mono (Set.preimage_mono (cover m (img o) n x))).trans ?_
    simp only [Set.preimage_iUnion]
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (funded_cover b.plan n)
      (by unfold Adaptive.sigma; positivity))
    refine (Finset.sum_le_card_nsmul _ _ _ fun _ _ =>
      strip_price m r (fits n le_rfl) (g.strips n) _).trans (le_of_eq ?_)
    rw [Finset.card_range,nsmul_eq_mul]
  · rw [← hr,← hη]
    refine le_trans ?_ (loss_price m r n (fits n le_rfl) (leftEdge b.plan n x)
      (observe b.plan n t+3*upper b.plan.R n) (2*wide b.plan n+1) (back b.plan n)
      (funded_box b.plan n v.2.1 v.2.2.1))
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (g.laws.mono ?_))
    intro w z e
    exact stays m (img o) (x := x) cut (z n m.msg).1 e

omit r in
/-- Path by path: if every strip around the ring is organised at the start of
level K and no damage of that level follows, the color at x is right at level K. -/
theorem held {K n t : ℕ} (k : 1 ≤ K) (x : ℤ) (cut : Cutoff b.plan n t) (l : K < n)
    {w : Strong.Path (ZMod N) (b.q+1)} (laws : ColorLaws (img o) (unroll w))
    (start_ok : ∀ i ∈ Finset.range N, unroll w ∉ poor m (img o) K i)
    (quiet : unroll w ∉ rectangle b K 0 (observe b.plan K t+3*upper b.plan.R K)
      (N/B b.plan.R K+1) (t+Twelve.span₀+15)) :
    unroll w ∈ F m (img o) x t K := by
  have Np : (0:ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have sc := scales_pos b.plan.large K
  have wrap (y : ℤ) : ∃ i ∈ Finset.range N, ∃ j : ℤ, y = (i:ℤ) + N*j := by
    refine ⟨(y % N).toNat,?_,y / N,?_⟩
    · have := Int.emod_lt_of_pos y Np
      have := Int.emod_nonneg y Np.ne'
      exact Finset.mem_range.mpr (by omega)
    · rw [Int.toNat_of_nonneg (Int.emod_nonneg y Np.ne')]
      exact (Int.emod_add_mul_ediv y N).symm
  have all (y : ℤ) : blue (img o) (unroll w) m.msg K (start b.plan K) y := by
    obtain ⟨i,hi,j,rfl⟩ := wrap y
    refine ((germ_repeats (unroll_repeats w j) m.msg K _ i).mpr ?_).1
    have good := start_ok i hi
    simp only [poor,Set.mem_ofPred_eq,not_not] at good
    refine good i le_rfl ?_
    norm_num [C₁,C₂,Twelve.span₀]
    omega
  have cl := undamaged quiet
  have rises : rise b.plan K ≤ rise b.plan n :=
    (monotone_nat_of_le_succ (fun i => by rw [rise_succ]; omega) : Monotone (rise b.plan)) l.le
  have bef := cut.before
  have late : upper b.plan.R K ≤ start b.plan K := by
    obtain ⟨j,rfl⟩ : ∃ j, K = j+1 := ⟨K-1,by omega⟩
    unfold start
    rw [rise_succ]
    norm_num [C₂,Twelve.span₀]
    omega
  have le : start b.plan K ≤ observe b.plan K t := by
    have early := lt_of_le_of_lt (Nat.mul_le_mul_left (C₂+stay) rises) bef
    unfold start observe
    rw [add_mul] at early
    omega
  have obs : observe b.plan K t ≤ t := Nat.sub_le _ _
  intro y _
  refine RingEnd.stays (img o) (unroll w) m.msg K (laws K m.msg).1 late all _ le ?_ y
  intro y s lo hi
  obtain ⟨i,hi',j,rfl⟩ := wrap y
  rw [scars_repeat (unroll_repeats w j)]
  refine cl i (by positivity) ?_ s hi ?_
  · have a := Nat.lt_div_mul_add (a := N) sc.1
    have b' := Finset.mem_range.mp hi'
    have e : N/B b.plan.R K*B b.plan.R K+B b.plan.R K = (N/B b.plan.R K+1)*B b.plan.R K := by ring
    rw [zero_add]
    exact_mod_cast b'.trans (a.trans_eq e)
  · have big : observe b.plan K t+3*upper b.plan.R K + (Twelve.span₀+12)*upper b.plan.R K ≤
        start b.plan K + (t+Twelve.span₀+15)*upper b.plan.R K := by
      have := Nat.le_mul_of_pos_right t sc.2.2
      nlinarith
    have big' : ((observe b.plan K t+3*upper b.plan.R K : ℕ):Time) +
        (((Twelve.span₀+12)*upper b.plan.R K : ℕ):Time) ≤
        (start b.plan K:Time) + (((t+Twelve.span₀+15)*upper b.plan.R K : ℕ):Time) := by
      exact_mod_cast big
    have lo' := add_lt_add_left lo (((t+Twelve.span₀+15)*upper b.plan.R K : ℕ):Time)
    have fin := big'.trans_lt lo'
    rw [add_right_comm] at fin
    have := lt_of_add_lt_add_right fin
    push_cast at this ⊢
    exact this

/-- Damage anywhere on the ring near time t, at the last level that fits. -/
theorem damage_price {ε : ℝ} (p : 0 < ε) {K n t : ℕ} (cut : Cutoff b.plan n t)
    (m' : Trial b c) (hm : m'.matrix = m.matrix) (hη' : m'.η = √ε) (hr' : m'.ratio = 1)
    (fits : ∀ j ≤ K, W*B b.plan.R j ≤ N) (last : N < W*B b.plan.R (K+1)) :
    μ.real (unroll (q := b.q+1) (N := N) ⁻¹' rectangle b K 0
      (observe b.plan K t+3*upper b.plan.R K) (N/B b.plan.R K+1) (t+Twelve.span₀+15)) ≤
      (W+1)*(Twelve.span₀+16)*t*(area b.plan.R K^2 * error b.plan.R (√ε) K) := by
  have r' : Seven.Wide.Obeys (Seven.Ring.ring N) m'.matrix μ := hm ▸ r
  refine (box_price m' r' K (fits K le_rfl) 0 _ _ _).trans ?_
  rw [hη',hr',one_mul,← mul_assoc]
  have er := (positive b.plan.large (Real.sqrt_pos.mpr p) K).1.le
  refine mul_le_mul_of_nonneg_right ?_ er
  have tp : 1 ≤ t := by have := cut.before; omega
  have B0 := (scales_pos b.plan.large K).1
  have cnt : N/B b.plan.R K ≤ W*Q b.plan.R K := by
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul B0).mpr (last.trans_le ?_))
    change W*(B b.plan.R K*Q b.plan.R K) ≤ _
    nlinarith
  have Q1 : 1 ≤ Q b.plan.R K := by
    have := (base_factors b.plan.large K).1; have := b.plan.large; omega
  have U1 : (1:ℝ) ≤ U b.plan.R K := by
    exact_mod_cast (show 1 ≤ U b.plan.R K by have := large_factors b.plan.large K; omega)
  have cells : ((N/B b.plan.R K+1:ℕ):ℝ) ≤ (W+1)*Q b.plan.R K := by
    have : N/B b.plan.R K+1 ≤ (W+1)*Q b.plan.R K := by nlinarith
    exact_mod_cast this
  have ticks : ((t+Twelve.span₀+15:ℕ):ℝ) ≤ (Twelve.span₀+16)*t := by
    have : t+Twelve.span₀+15 ≤ (Twelve.span₀+16)*t := by nlinarith
    exact_mod_cast this
  have ar := area_ge b.plan.large K
  have Qa : (Q b.plan.R K:ℝ) ≤ area b.plan.R K^2 := by
    have : (Q b.plan.R K:ℝ) ≤ area b.plan.R K := le_mul_of_one_le_right (by positivity) U1
    nlinarith
  rw [Nat.cast_mul]
  calc
    _ ≤ ((W+1)*Q b.plan.R K:ℝ) * ((Twelve.span₀+16)*t) := by
      exact mul_le_mul cells ticks (by positivity) (by positivity)
    _ = (W+1)*(Twelve.span₀+16)*t*Q b.plan.R K := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left Qa (by positivity)

/-- Times beyond the last level K that fits. `m'` prices damage with √ε. -/
theorem late (g : Ready' m o μ) (hc : 1 < c) (hf : Ready b.plan) {ε : ℝ} (p : 0 < ε)
    (e : ε ≤ (limit c b.plan)^2) (hη : m.η = limit c b.plan) (hr : m.ratio = ε/(limit c b.plan)^2)
    (m' : Trial b c) (hm : m'.matrix = m.matrix) (hη' : m'.η = √ε) (hr' : m'.ratio = 1)
    {K n t : ℕ} (k : 1 ≤ K) (x : ℤ) (cut : Cutoff b.plan n t) (l : K < n)
    (fits : ∀ j ≤ K, W*B b.plan.R j ≤ N) (last : N < W*B b.plan.R (K+1)) :
    μ.real (unroll ⁻¹' wrong b m.msg x t) ≤
      (N:ℝ)^(-c) + (2*constant c b.plan/limit c b.plan)*ε +
        (W+1)*(Twelve.span₀+16)*t*(area b.plan.R K^2 * error b.plan.R (√ε) K) := by
  obtain ⟨a,s⟩ := below r g x cut
  have a := a.resolve_right (not_not.mpr (fits 0 (Nat.zero_le K)))
  let G := fun j => unroll (q := b.q+1) (N := N) ⁻¹' F m (img o) x t j
  have low : unroll ⁻¹' wrong b m.msg x t ⊆ (G 0)ᶜ ∪ (unroll ⁻¹' (wrong b m.msg x t ∩ F m (img o) x t 0)) :=
    fun w h => (em (w ∈ G 0)).elim (fun l => Or.inr ⟨h,l⟩) Or.inl
  have h1 := (measureReal_mono (μ := μ) low).trans (measureReal_union_le _ _)
  have h2 := cascade μ b.plan m.η m.ratio K G fun j j' => s j (j'.trans l) (fits j j'.le)
  have h3 := (startupExit c b.plan hc hf ε p e).2.2.2 K
  have lossK : 0 ≤ ε/(limit c b.plan)^2 * SelfOrg.loss b.plan (limit c b.plan) K := by
    rw [← hr,← hη]
    exact mul_nonneg m.ratio_pos.le (mul_nonneg (zero_le_one.trans (funded_read b.plan K))
      (positive b.plan.large m.pos K).1.le)
  let box := rectangle b K 0 (observe b.plan K t+3*upper b.plan.R K) (N/B b.plan.R K+1) (t+Twelve.span₀+15)
  have top : μ.real (G K)ᶜ ≤ μ.real (⋃ i ∈ Finset.range N, unroll ⁻¹' poor m (img o) K i) +
      μ.real (unroll ⁻¹' box) := by
    refine le_trans ?_ (measureReal_union_le _ _)
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (g.laws.mono ?_))
    intro w laws miss
    by_contra no
    rw [Set.mem_union,not_or] at no
    apply miss
    refine held k x cut l laws (fun i hi bad => no.1 (Set.mem_iUnion₂.mpr ⟨i,hi,bad⟩)) no.2
  have organise : μ.real (⋃ i ∈ Finset.range N, unroll ⁻¹' poor m (img o) K i) ≤ (N:ℝ)^(-c) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul (Finset.range N)
      (fun i : ℕ => μ.real (unroll ⁻¹' poor m (img o) K (i:ℤ))) _ fun i _ =>
      strip_price m r (fits K le_rfl) (g.strips K) (i:ℤ)).trans ?_)
    rw [Finset.card_range,nsmul_eq_mul]
    exact RingEnd.start_term b.plan hc hf (Nat.pos_of_ne_zero (NeZero.ne N)) last
  have damage := damage_price r p cut m' hm hη' hr' fits last
  rw [hη,hr] at a h2
  linarith
end Accuracy

/-- The premise of the line theorem, unchanged: a family of machines whose
path-by-path obligations hold in every trial on the line. -/
def Machine (d : ℝ) (g : Bottom) (u : Nineteen.Scheme g) : Prop :=
  Margins d g.plan ∧ ∃ s : Twenty.Hardware u, Twenty.Uniform u s ∧
    ∀ t : Trial g d, Twenty.Physical u s t ∧ LocalTransport (Nineteen.scheme u) t ∧
      ScoredDevelopment t (Nineteen.scheme u) s.germ

variable {b : Bottom} {c : ℝ} {o : Nineteen.Scheme b}

/-- Every law on the ring that starts right inherits all path facts. -/
theorem machine_ready (hc : 1 < c) (h : Machine c b o) (m : Trial b c) {N : ℕ} [NeZero N]
    {μ : Measure (Strong.Path (ZMod N) (b.q+1))} [IsProbabilityMeasure μ]
    (init : ∀ᵐ w ∂μ, w 0 = fun _ => b.init m.msg) : Ready' m o μ := by
  obtain ⟨a,v,k,r⟩ := h
  have z := Twenty.copies_present o v m (r m).1
  have cl := Twenty.clean o v m k (r m).1
  have src := copies_pay (Nineteen.scheme o) m z.1
  have f := funded (Nineteen.scheme o) m cl src
  have tr := scoreTrails m (Nineteen.scheme o) a (r m).2.1 (r m).2.2
  have pr := both_laws (Nineteen.scheme o) m (r m).2.1 z.2
  have good : ∀ᵐ w ∂μ, unroll w ∈ SelfOrg.starts m := by
    filter_upwards [init] with w e
    change unroll w 0 = _
    simp only [unroll,e]
    rfl
  refine ⟨?_,all_spent m _ (Nineteen.scheme o) hc a.ready a.enough f src tr ?_⟩
  · filter_upwards [good] with w e
    exact fun n => pr n _ e (f.history _ e n) (f.history _ e (n+1))
  · refine (ae_map_iff unroll_meas.aemeasurable ?_).mpr good
    have : SelfOrg.starts m = ⋂ x : ℤ, {w : Sample b | w 0 x = b.init m.msg} := by
      ext w; simp [SelfOrg.starts,funext_iff]
    rw [this]
    exact MeasurableSet.iInter fun x =>
      ((measurable_pi_apply x).comp (measurable_pi_apply 0)) (measurableSet_singleton _)

/-- A trial on the line with a given message and analysis level. Only its
message, noise bound and starting row are used on the ring. -/
theorem trial_exists (s : Strong.Word 1) {η q ε : ℝ} (pos : 0 < η) (small : η ≤ limit c b.plan)
    (qp : 0 < q) (q1 : q ≤ 1) (e : 0 ≤ ε) (near : ε ≤ q*η^2) :
    ∃ m : Trial b c, m.msg = s ∧ m.η = η ∧ m.ratio = q ∧ m.matrix = ⟨Seven.fair b.tr,ε,e⟩ := by
  obtain ⟨μ,r⟩ := Strong.rectangles_exist Strong.line (Seven.fair b.tr) (b.init s) ε e
  exact ⟨⟨s,η,pos,small,q,qp,q1,⟨Seven.fair b.tr,ε,e⟩,⟨rfl,near⟩,μ,r⟩,rfl,rfl,rfl,rfl⟩

theorem gather_early {p C₀ C' a n T ε s : ℝ} (h : p < T + C₀*ε) (c0 : 0 ≤ C₀) (c1 : 1 ≤ C')
    (n0 : 0 ≤ n) (e : 0 ≤ ε) (s0 : 0 ≤ s) (aa : a = C₀+C') : p < T + a*n + a*ε + a*s := by
  subst aa
  have := mul_nonneg (add_nonneg c0 (zero_le_one.trans c1)) n0
  have := mul_nonneg (add_nonneg c0 (zero_le_one.trans c1)) s0
  have := mul_nonneg (zero_le_one.trans c1) e
  linarith [add_mul C₀ C' ε]

theorem gather_late {p C₀ C' a n T ε s : ℝ} (h : p ≤ n + C₀*ε + C'*s) (c0 : 0 ≤ C₀) (c1 : 1 ≤ C')
    (n0 : 0 ≤ n) (T0 : 0 < T) (e : 0 ≤ ε) (s0 : 0 ≤ s) (aa : a = C₀+C') :
    p < T + a*n + a*ε + a*s := by
  subst aa
  have := mul_nonneg (sub_nonneg.mpr c1) n0
  have := mul_nonneg c0 n0
  have := mul_nonneg c0 s0
  have := mul_nonneg (zero_le_one.trans c1) e
  linarith [add_mul C₀ C' ε,add_mul C₀ C' n,add_mul C₀ C' s,sub_mul C' 1 n]

theorem all_of_machine (hc : 1 < c) (h : Machine c b o) :
    RemembersAll (Seven.fair b.tr) b.color c := by
  have hf : Ready b.plan := h.1.ready
  obtain ⟨l,lp,l1,_⟩ := limit_bounds c b.plan
  obtain ⟨c₂,δ,N₀,hc₂,δp,δ1,N0,noise⟩ := RingEnd.noise_term b.plan hf
  let C₀ := 2*constant c b.plan/limit c b.plan
  let C' : ℝ := (W+1)*(Twelve.span₀+16)
  have C0p : 0 < C₀ := by positivity
  have Cp : 1 ≤ C' := by
    have : (0:ℝ) ≤ W := by positivity
    have : (0:ℝ) ≤ Twelve.span₀ := by positivity
    simp only [C']; nlinarith
  have line : SelfOrg.LastEstimates b c := by
    refine last_of_color (shown (Nineteen.scheme o)) fun t => ?_
    obtain ⟨a,v,k,r⟩ := h
    have z := Twenty.copies_present o v t (r t).1
    have cl := Twenty.clean o v t k (r t).1
    have src := copies_pay (Nineteen.scheme o) t z.1
    have f := funded (Nineteen.scheme o) t cl src
    exact ⟨organization t _ hc hf (scoreTransfer t _ hc hf a.enough f src
      (scoreTrails t _ a (r t).2.1 (r t).2.2)),
      coloring _ t f (both_laws _ t (r t).2.1 z.2)⟩
  refine ⟨C₀+C',min δ ((limit c b.plan)^2),c₂,N₀,by linarith,lt_min δp (by positivity),
    (min_le_left _ _).trans δ1,hc₂,N0,fun s => ⟨b.init s,b.initial s,fun ε e small => ?_⟩⟩
  have small₁ := small.trans (min_le_left _ _)
  have small₂ := small.trans (min_le_right _ _)
  have ql : ε/(limit c b.plan)^2 ≤ 1 := (div_le_one (by positivity)).mpr small₂
  have qe : ε/(limit c b.plan)^2*(limit c b.plan)^2 = ε := div_mul_cancel₀ _ (by positivity)
  constructor
  · intro μ r x t tp
    have := r.1
    obtain ⟨n,cut⟩ := cutoff b.plan t tp
    obtain ⟨F,Y,a⟩ := line s (limit c b.plan) lp le_rfl (ε/(limit c b.plan)^2) (by positivity) ql
      ⟨Seven.fair b.tr,ε,e.le⟩ ⟨rfl,qe.ge⟩ μ r x t n cut
    have := accuracy μ b.plan c n hc hf e small₂ cut a
    refine this.trans_le ?_
    have : 0 ≤ C'*ε := by positivity
    change _ + C₀*ε ≤ _
    linarith [add_mul C₀ C' ε]
  · intro N hN μ r x t tp
    have : NeZero N := ⟨by omega⟩
    have := r.1
    obtain ⟨m,ms,mη,mr,mm⟩ := trial_exists (b := b) (c := c) s lp le_rfl
      (show 0 < ε/(limit c b.plan)^2 by positivity) ql e.le qe.ge
    have root : √ε ≤ limit c b.plan := Real.sqrt_le_iff.mpr ⟨lp.le,small₂⟩
    obtain ⟨m',_,mη',mr',mm'⟩ := trial_exists (b := b) (c := c) s (Real.sqrt_pos.mpr e) root
      zero_lt_one le_rfl e.le (by rw [one_mul,Real.sq_sqrt e.le])
    have r' : Seven.Wide.Obeys (Seven.Ring.ring N) m.matrix μ := by rw [mm]; exact r.2.2
    have g : Ready' m o μ := machine_ready hc h m (by rw [ms]; exact r.2.1)
    obtain ⟨K,k,lo,hi,price⟩ := noise N hN
    have fits : ∀ j ≤ K, W*B b.plan.R j ≤ N := fun j jk =>
      (Nat.mul_le_mul_left _ (monotone_nat_of_le_succ
        (fun i => by have := RingEnd.B_next b.plan i; omega) jk)).trans lo
    obtain ⟨y,rfl⟩ := ZMod.intCast_surjective x
    have same : {w : Strong.Path (ZMod N) (b.q+1) | Strong.read b.color (w t (y:ZMod N)) ≠ s} =
        unroll ⁻¹' wrong b m.msg y t := by rw [ms]; rfl
    rw [same]
    obtain ⟨n,cut⟩ := cutoff b.plan t tp
    have hN' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have t1 : 0 < (t:ℝ) := by exact_mod_cast tp
    have n1 : 0 < (N:ℝ)^(-c) := Real.rpow_pos_of_pos hN' _
    have t2 : 0 < (t:ℝ)^(-c) := Real.rpow_pos_of_pos t1 _
    have h1 : 0 < ε^h0 N c₂ := Real.rpow_pos_of_pos e _
    have s1 : 0 ≤ (t:ℝ)*ε^h0 N c₂ := (mul_pos t1 h1).le
    rw [mul_assoc (C₀+C') (t:ℝ)]
    by_cases big : n ≤ K
    · exact gather_early (early r' g hc hf e small₂ mη mr y cut fun j jn => fits j (jn.trans big))
        C0p.le Cp n1.le e.le s1 rfl
    · have L := late r' g hc hf e small₂ mη mr m' (mm'.trans mm.symm) mη' mr' k y cut
        (not_le.mp big) fits hi
      have pr := mul_le_mul_of_nonneg_left (price ε e small₁)
        (mul_nonneg (zero_le_one.trans Cp) t1.le)
      have same : RingEnd.h0 N c₂ = h0 N c₂ := rfl
      rw [same,mul_assoc C' (t:ℝ) (ε^h0 N c₂)] at pr
      exact gather_late (L.trans (add_le_add_right pr _)) C0p.le Cp n1.le t2 e.le s1 rfl

/-- **Lines and rings together.** The left side is word for word the premise of
`Lift21.ScoredTargetGoal`, which the project's open fields supply. -/
theorem full : (∀ d : ℝ, 1 < d →
    ∃ g : Bottom, Margins d g.plan ∧ ∃ u : Nineteen.Scheme g,
      ∃ s : Twenty.Hardware u, Twenty.Uniform u s ∧
        ∀ t : Trial g d, Twenty.Physical u s t ∧ LocalTransport (Nineteen.scheme u) t ∧
          ScoredDevelopment t (Nineteen.scheme u) s.germ) → FullTarget := by
  intro h d hd
  obtain ⟨g,a,u,s,k,r⟩ := h d hd
  exact ⟨g.q+1,1,_,_,all_of_machine hd (o := u) ⟨a,s,k,r⟩⟩

end
end Gacs.Paper.RingTarget
#print axioms Gacs.Paper.RingTarget.full
