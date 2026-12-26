module

public import Race.Board
public import Race.Station
public import Gacs.Paper.Time19.Apart

/-! §21.11. The plan of a block is a rule for the coins: all its wants are told by the past, lie far enough inside and before
the end, and those of one round do not overlap, nor do those of different rounds. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
noncomputable section

namespace Pressure
open Control Trio
open Ten (Input)
open Race.Dates (many spent)
variable {g : Goal}

namespace Spot
variable {p : Spot g} {J C : ℕ} {x : ℝ} {w v : Sample (installed g).base} {hw : w ∈ p.waits} {hv : v ∈ p.waits}
  {κ κ' l l' ρ ρ' a a' : ℕ} {y y' o : ℤ} {b b' : Bool} {T : Time}

theorem big_eq (p : Spot g) : big (installed g).plan p.n = (((installed g).lev p.n).Q:ℤ)*p.body' := by
  have := (limits ((installed g).lev p.n)).1
  change (((((installed g).lev p.n).next.B:ℕ)):ℤ) = _
  rw [this]; push_cast; rfl

theorem big_pos (p : Spot g) : 0 < big (installed g).plan p.n := by
  have : (0:ℤ) < p.body' := by exact_mod_cast p.body'_pos
  have := (limits ((installed g).lev p.n)).2.1
  rw [big_eq]
  have q : 0 < ((installed g).lev p.n).Q := by have := reach_modulus ((installed g).lev p.n); omega
  have : (0:ℤ) < (((installed g).lev p.n).Q:ℤ) := by exact_mod_cast q
  positivity

theorem post_near (p : Spot g) (w : Sample (installed g).base) :
    |p.post w-p.x| ≤ 35*big (installed g).plan p.n ∧ |p.post w-station (installed g) p.n p.x w| = 5*big (installed g).plan p.n := by
  have loc := stationLoc (installed g) p.n p.x w
  have := big_pos p
  change |station (installed g) p.n p.x w-p.x| ≤ 40*big (installed g).plan p.n at loc
  rw [abs_le] at loc
  unfold post
  split
  · exact ⟨by rw [abs_le]; omega,by rw [add_sub_cancel_left,abs_of_pos (by omega)]⟩
  · refine ⟨by rw [abs_le]; omega,?_⟩
    rw [show station (installed g) p.n p.x w-5*big (installed g).plan p.n-station (installed g) p.n p.x w = -(5*big (installed g).plan p.n) by ring,
      abs_neg,abs_of_pos (by omega)]

theorem base_near : |p.base x w hw-p.post w| ≤ 7*big (installed g).plan p.n := by
  have := big_pos p
  unfold base
  rcases pickOr_or (p.giant x w hw) (pickOr (p.small x w hw) (p.post w)) with h|h
  · exact h.2
  rw [h]
  rcases pickOr_or (p.small x w hw) (p.post w) with h|h
  · exact h.2
  rw [h,sub_self,abs_zero]; omega

section past
variable (F : p.Fits J C x) (seed : Seeded)
include F seed

omit seed in
theorem post_past (_seed : Seeded) (eq : agrees (sites (installed g).plan p.n p.x) T w v) (h : p.clk x ≤ T) : p.post w = p.post v := by
  have : station (installed g) p.n p.x w = station (installed g) p.n p.x v := by
    refine seenStation _ _ _ _ _ _ (agreeSeen eq) (le_trans ?_ (F.start.trans h))
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  unfold post; rw [this]

omit F seed in
theorem x_t₁ (_F : p.Fits J C x) (_seed : Seeded) : p.clk x ≤ p.clk (p.t₁ x) := clk_mono (by
  unfold t₁ lagU
  have : (0:ℝ) < 90*(1600*4^p.top) := by positivity
  linarith)

theorem giant_past (eq : agrees (sites (installed g).plan p.n p.x) T w v) (h : p.clk (p.t₁ x)+(9100*p.hi:ℕ) ≤ T) {c : ℤ}
    (G : p.giant x w hw c) : p.giant x v hv c := by
  obtain ⟨⟨s,κ,h1,h2,h3,h4⟩,h5⟩ := G
  refine ⟨⟨s,κ,h1,(told' seed eq ((add_le_add_left h3 _).trans h)).mp h2,h3,h4⟩,?_⟩
  rw [←post_past F seed eq ((x_t₁ F seed).trans (le_self_add.trans h))]; exact h5

theorem small_past (eq : agrees (sites (installed g).plan p.n p.x) T w v) (h : p.clk (p.t₁ x)+(9100*p.hi:ℕ) ≤ T) {c : ℤ}
    (G : p.small x w hw c) : p.small x v hv c := by
  refine ⟨(told' seed eq h).mp G.1,?_⟩
  rw [←post_past F seed eq ((x_t₁ F seed).trans (le_self_add.trans h))]; exact G.2

theorem base_past (eq : agrees (sites (installed g).plan p.n p.x) T w v) (h : p.clk (p.t₁ x)+(9100*p.hi:ℕ) ≤ T) :
    p.base x w hw = p.base x v hv := by
  unfold base
  have e1 : p.giant x w hw = p.giant x v hv := funext fun c => propext ⟨giant_past F seed eq h,giant_past F seed eq.flip h⟩
  have e2 : p.small x w hw = p.small x v hv := funext fun c => propext ⟨small_past F seed eq h,small_past F seed eq.flip h⟩
  rw [e1,e2,post_past F seed eq ((x_t₁ F seed).trans (le_self_add.trans h))]

theorem stopped_past (eq : agrees (sites (installed g).plan p.n p.x) l w v) (h : p.clk (p.t₁ x)+(9100*p.hi:ℕ) ≤ l)
    (S : p.stopped x w hw l) : p.stopped x v hv l := by
  obtain ⟨s,h1,h2,c,κ,h3,h4,h5⟩ := S
  refine ⟨s,h1,h2,c,κ,h3,(told seed eq ?_).mp h4,by rw [←base_past F seed eq h]; exact h5⟩
  rw [high_cast]
  exact_mod_cast (by omega : s+9006*p.hi ≤ l)

omit seed in
/-- The first dates are well before the calls of an attempt. -/
theorem after₁ {t : ℝ} (h : p.t₁ x+1 ≤ t) : p.clk (p.t₁ x)+(9100*p.hi:ℕ) ≤ p.clk t :=
  (clk_gap F.t₁0 (by norm_num) 9100 (by have := Rbig g; norm_num at this ⊢; linarith)).trans (clk_mono h)

theorem job_past (h : p.toll w hw (p.base x w hw) (p.job J C x ρ a) κ y l) (eq : agrees (sites (installed g).plan p.n p.x) l w v) :
    p.base x w hw = p.base x v hv ∧ p.clk (p.t₁ x)+(9100*p.hi:ℕ) ≤ l ∧ p.toll v hv (p.base x v hv) (p.job J C x ρ a) κ y l ∧
      (p.loud w hw (p.base x w hw) (p.job J C x ρ a) κ y l ↔ p.loud v hv (p.base x v hv) (p.job J C x ρ a) κ y l) := by
  have t0 : 0 ≤ (p.job J C x ρ a).t := F.t₁0.trans (F.from₁ ρ a)
  have late : p.clk (p.t₁ x)+(9100*p.hi:ℕ) ≤ l := (after₁ F (by
    have := F.from₁ ρ a
    have := four1 ρ
    change _ ≤ p.when J C x ρ a+4^ρ
    linarith)).trans h.lo
  have e := base_past (hw:=hw) (hv:=hv) F seed eq late
  refine ⟨e,late,by rw [←e]; exact h.past seed t0 eq,?_⟩
  rw [←e]
  exact ⟨fun k => k.past seed t0 eq,fun k => k.past seed t0 eq.flip⟩

theorem bridge_past (eq : agrees (sites (installed g).plan p.n p.x) l w v) (h : p.clk (p.tJ x+4^p.low) ≤ l) :
    p.base x w hw = p.base x v hv ∧
      (p.toll w hw (p.base x w hw) (p.bridge x) κ y l → p.toll v hv (p.base x v hv) (p.bridge x) κ y l) ∧
      (p.loud w hw (p.base x w hw) (p.bridge x) κ y l ↔ p.loud v hv (p.base x v hv) (p.bridge x) κ y l) := by
  have p4 := four1 p.low
  have tj : p.t₁ x+1 ≤ p.tJ x := by unfold tJ; linarith
  have t0 : 0 ≤ (p.bridge x).t := by have := F.t₁0; change 0 ≤ p.tJ x; linarith
  have late : p.clk (p.t₁ x)+(9100*p.hi:ℕ) ≤ l := (after₁ F (by linarith)).trans h
  have e := base_past (hw:=hw) (hv:=hv) F seed eq late
  rw [←e]
  exact ⟨rfl,fun k => k.past seed t0 eq,fun k => k.past seed t0 eq,fun k => k.past seed t0 eq.flip⟩

theorem champ_past (eq : agrees (sites (installed g).plan p.n p.x) l w v) (up : p.low < κ) (h : p.clk (p.mile x κ+p.lagU/2) ≤ l) :
    p.champ x w hw κ = p.champ x v hv κ := by
  have p4 := four1 p.low
  have L := F.lagEq
  have m1 : p.t₁ x+1 ≤ p.mile x κ := by
    unfold mile t₁
    have : (1:ℝ) ≤ (κ:ℝ)-p.low := by have : (p.low:ℝ)+1 ≤ κ := by exact_mod_cast up
                                     linarith
    have := mul_le_mul_of_nonneg_right (by linarith : 110 ≤ 100+10*((κ:ℝ)-p.low)) (by rw [L]; positivity : 0 ≤ p.lagU)
    linarith
  have m0 : 0 ≤ p.mile x κ := by have := F.t₁0; linarith
  have g1 : p.clk (p.mile x κ)+(9100*p.hi:ℕ) ≤ l := (clk_gap m0 (by rw [L]; positivity) 9100 (by
    have := Rbig g
    have : (1:ℝ) ≤ p.lagU/2 := by rw [L]; linarith
    have := mul_le_mul this (Rbig g) (by norm_num) (by linarith)
    norm_num at this ⊢; linarith)).trans h
  have e := base_past (hw:=hw) (hv:=hv) F seed eq ((add_le_add_left (clk_mono (by linarith)) _).trans g1)
  unfold champ
  rw [e]
  congr 1
  funext c
  rw [propext (told' (hw:=hw) (hv:=hv) seed eq g1)]
  rfl

theorem cheer_past (eq : agrees (sites (installed g).plan p.n p.x) l w v) (h : p.cheer x w hw κ y l) : p.cheer x v hv κ y l := by
  rcases h with ⟨h1,h2,h3⟩|⟨h1,h2,h3,h4⟩
  · refine .inl ⟨h1,(bridge_past F seed eq ((clk_mono ?_).trans h2.2.2)).2.2.mp h2,h3⟩
    change p.tJ x+4^p.low ≤ p.tJ x+3201*4^p.low+4^p.low/2
    have := four1 p.low
    linarith
  · exact .inr ⟨h1,h2,h3,h4.trans (champ_past F seed eq h1 h2)⟩

theorem large_past (eq : agrees (sites (installed g).plan p.n p.x) l w v) (h : p.large x w hw κ y l) : p.large x v hv κ y l :=
  ⟨h.call.past seed eq le_rfl,h.size,h.lo,h.hi,by rw [←post_past F seed eq h.lo]; exact h.close⟩

/-- The wants of a round are told by the past. -/
theorem plan_past {i : Option (ℕ × ℕ)} {r : Lift21.Request} (h : p.plan J C x w hw i r)
    (eq : agrees (sites (installed g).plan p.n p.x) (anchorTime r) w v) : p.plan J C x v hv i r := by
  obtain ⟨b,y,t⟩ := r
  rcases i with _|⟨ρ,a⟩
  · obtain ⟨κ,l,rfl,h⟩ := h
    have eq : agrees (sites (installed g).plan p.n p.x) l w v := eq
    refine ⟨κ,l,rfl,?_⟩
    cases h with
    | middle ρ h1 h2 h3 =>
      obtain ⟨_,_,h4,h5⟩ := job_past (hv:=hv) F seed h3 eq
      rw [show decide (p.loud w hw (p.base x w hw) (p.job J C x ρ 0) κ y l) = decide (p.loud v hv (p.base x v hv) (p.job J C x ρ 0) κ y l) from
        decide_eq_decide.mpr h5]
      exact .middle ρ h1 h2 h4
    | bridge h1 h2 => exact .bridge h1 ((bridge_past F seed eq h2.lo).2.1 h2)
    | large h1 =>
      rw [show decide (p.cheer x w hw κ y l) = decide (p.cheer x v hv κ y l) from
        decide_eq_decide.mpr ⟨cheer_past F seed eq,cheer_past F seed eq.flip⟩]
      exact .large (large_past F seed eq h1)
  · obtain ⟨κ,l,rfl,h1,h2,h3,h4,h5⟩ := h
    have eq : agrees (sites (installed g).plan p.n p.x) l w v := eq
    obtain ⟨_,h6,h7,h8⟩ := job_past (hv:=hv) F seed h3 eq
    refine ⟨κ,l,rfl,h1,h2,h7,fun s => h4 (stopped_past F seed eq.flip h6 s),?_⟩
    rw [h5,show decide (p.loud w hw (p.base x w hw) (p.job J C x ρ a) κ y l) = decide (p.loud v hv (p.base x v hv) (p.job J C x ρ a) κ y l) from
        decide_eq_decide.mpr h8]
end past

/-! Places and dates of the wants. -/
section places
variable (F : p.Fits J C x)

theorem lowBody (p : Spot g) (F : p.Fits J C x) : 800000000000*4^p.low ≤ ((installed g).lev p.n).Q := by
  have h1 : 4^p.top ≤ 4*(5*((installed g).lev p.n).Q) := pow_rank (by have := reach_modulus ((installed g).lev p.n); omega)
  rw [F.lowEq,pow_add] at h1
  have : (4:ℕ)^24 = 281474976710656 := by norm_num
  rw [this] at h1
  have : 0 < 4^p.low := by positivity
  omega
include F

/-- Distances of the scale of the finish are small. -/
theorem tiny {c : ℤ} {r : ℝ} (h : |(c:ℝ)-o| ≤ r*p.body') (hr : r ≤ 800000000000*4^p.low) : |c-o| ≤ big (installed g).plan p.n := by
  have h1 : (800000000000*4^p.low:ℝ) ≤ ((installed g).lev p.n).Q := by exact_mod_cast lowBody p F
  have h2 : |(c:ℝ)-o| ≤ (((installed g).lev p.n).Q:ℝ)*p.body' :=
    h.trans (mul_le_mul_of_nonneg_right (hr.trans h1) (Nat.cast_nonneg _))
  rw [big_eq]
  exact_mod_cast h2

theorem job_far (h : ρ < p.low) (ha : a ≤ many (p.quick J) C (2*ρ)) (G : p.toll w hw o (p.job J C x ρ a) κ y l) :
    |(y:ℝ)-o| ≤ (27000000000*4^p.low)*p.body' := by
  have h1 : |(y:ℝ)-p.star w hw o (p.job J C x ρ a)| ≤ 24100*4^ρ*p.body' := G.close
  have h2 := star_close (w:=w) (hw:=hw) (o:=o) (F.β0 ρ a)
  have h3 := abs_sub_le (y:ℝ) (p.star w hw o (p.job J C x ρ a)) o
  have h4 := mul_le_mul_of_nonneg_right (F.βle h ha) (Nat.cast_nonneg (α:=ℝ) p.body')
  linarith

omit F in
theorem bridge_far (_F : p.Fits J C x) (G : p.toll w hw o (p.bridge x) κ y l) : |(y:ℝ)-o| ≤ (300000000000*4^p.low)*p.body' := by
  have h1 : |(y:ℝ)-p.star w hw o (p.bridge x)| ≤ 24100*4^p.low*p.body' := G.close
  have h2 : |(p.star w hw o (p.bridge x):ℝ)-o| ≤ (2*p.Rad)*p.body' := star_close (w:=w) (hw:=hw) (o:=o) (J:=p.bridge x) (by
    change (0:ℝ) ≤ 2*p.Rad; positivity)
  have h3 := abs_sub_le (y:ℝ) (p.star w hw o (p.bridge x)) o
  unfold Rad at h2
  push_cast at h2
  have : (0:ℝ) ≤ 4^p.low*p.body' := by positivity
  linarith

theorem job_time (h : ρ < p.low) (ha : a < many (p.quick J) C (2*ρ)) (G : p.toll w hw o (p.job J C x ρ a) κ y l) :
    p.clk x ≤ l ∧ ((l+5*p.hi:ℕ):Time) ≤ p.clk (p.tJ x) := by
  have h1 := F.from₁ ρ a
  have h2 := F.till h (a:=a+1) ha
  rw [F.next] at h2
  refine ⟨(clk_mono ?_).trans G.lo,G.hi.trans (clk_mono h2)⟩
  change x ≤ p.when J C x ρ a+4^ρ
  have := four1 ρ
  have : (0:ℝ) < 90*(1600*4^p.top) := by positivity
  unfold t₁ lagU at h1
  linarith

theorem bridge_time (G : p.toll w hw o (p.bridge x) κ y l) : p.clk (p.tJ x) ≤ l ∧ ((l+5*p.hi:ℕ):Time) ≤ p.clk (p.ending x) :=
  ⟨(clk_mono (by change p.tJ x ≤ p.tJ x+4^p.low; have := four1 p.low; linarith)).trans G.lo,G.hi.trans (clk_mono F.jump)⟩

omit F in
theorem x_tJ (_F : p.Fits J C x) : p.clk x ≤ p.clk (p.tJ x) := clk_mono (by
  unfold tJ t₁ lagU
  have : (0:ℝ) < 90*(1600*4^p.top)+68010*4^p.low := by positivity
  linarith)

theorem tJ_end : p.clk (p.tJ x) ≤ p.clk (p.ending x) := clk_mono (by
  have := F.jump
  have := four1 p.low
  linarith)

/-- All wants lie between the first and the last date, not far from the target. -/
theorem plan_place {i : Option (ℕ × ℕ)} {b : Bool} {y : ℤ} {t : Time} (h : p.plan J C x w hw i (b,y,t)) :
    ∃ κ l : ℕ, t = l ∧ p.call w hw κ y l ∧ p.clk x ≤ l ∧ ((l+5*p.hi:ℕ):Time) ≤ p.clk (p.ending x) ∧
      |y-p.x| ≤ 65*big (installed g).plan p.n := by
  have h1 := (post_near p w).1
  have h2 := base_near (x:=x) (w:=w) (hw:=hw)
  have h3 := big_pos p
  have key {r : ℝ} (k : |(y:ℝ)-p.base x w hw| ≤ r*p.body') (hr : r ≤ 800000000000*4^p.low) : |y-p.x| ≤ 65*big (installed g).plan p.n := by
    have h4 := tiny F k hr
    rw [abs_le] at *
    omega
  have four : (0:ℝ) < 4^p.low := by positivity
  have ql := F.quickLow
  rcases i with _|⟨ρ,a⟩
  · obtain ⟨κ,l,rfl,h⟩ := h
    refine ⟨κ,l,rfl,?_⟩
    cases h with
    | middle ρ a1 a2 a3 =>
      have pos : 0 < many (p.quick J) C (2*ρ) := Race.Dates.many_pos F.many' _
      have t := job_time F a2 pos a3
      exact ⟨a3.call,t.1,t.2.trans (tJ_end F),key (job_far F a2 (Nat.zero_le _) a3) (by linarith)⟩
    | bridge a1 a2 =>
      have t := bridge_time F a2
      exact ⟨a2.call,(x_tJ F).trans t.1,t.2,key (bridge_far F a2) (by linarith)⟩
    | large a1 =>
      refine ⟨a1.call,a1.lo,a1.hi,?_⟩
      have := a1.close
      rw [abs_le] at *
      omega
  · obtain ⟨κ,l,rfl,a1,a2,a3,_⟩ := h
    have t := job_time F (by omega) a2 a3
    exact ⟨κ,l,rfl,a3.call,t.1,t.2.trans (tJ_end F),key (job_far F (by omega) a2.le a3) (by linarith)⟩
end places

/-! Wants do not meet. -/
section meet

theorem gap_big (g : Goal) (κ : ℕ) : 9200 ≤ gap g κ := by
  have h : 10^30 ≤ (installed g).plan.R := vast' g
  have : 10^30*1 ≤ (installed g).plan.R*4^κ := Nat.mul_le_mul h (Nat.one_le_iff_ne_zero.mpr (by positivity))
  unfold gap; omega

/-- Two requests are free when their dates are apart. -/
theorem free_time (h : ((l+5*p.hi:ℕ):Time) ≤ l') :
    Disjoint (exposure (installed g).plan p.n (b,y,((l:ℕ):Time))) (exposure (installed g).plan p.n (b',y',((l':ℕ):Time))) := by
  refine apartTime (le_trans ?_ h)
  change ((l:ℕ):Time)+3*((p.hi:ℕ):Time) ≤ _
  exact_mod_cast (by omega : l+3*p.hi ≤ l+5*p.hi)

theorem free_place (h : (3*p.body':ℤ) ≤ |y-y'|) {t t' : Time} :
    Disjoint (exposure (installed g).plan p.n (b,y,t)) (exposure (installed g).plan p.n (b',y',t')) := by
  apply Set.disjoint_left.mpr
  rintro v ⟨h1,_⟩ ⟨h2,_⟩
  have m1 := Ten.in_I.mp (show v.1 ∈ Ten.I (B (installed g).plan.R p.n) y false from h1)
  have m2 := Ten.in_I.mp (show v.1 ∈ Ten.I (B (installed g).plan.R p.n) y' false from h2)
  change (3*(B (installed g).plan.R p.n:ℕ):ℤ) ≤ _ at h
  simp only [Bool.false_eq_true,ite_false] at m1 m2
  rcases abs_cases (y-y') with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] at h <;> omega

/-- Two different calls do not meet. -/
theorem calls_free (h : p.call w hw κ y l) (h' : p.call w hw κ' y' l') (ne : (y,l) ≠ (y',l')) :
    Disjoint (atSite (installed g).plan p.n y ((l:ℕ):Time)) (atSite (installed g).plan p.n y' ((l':ℕ):Time)) := by
  have g1 := Nat.mul_le_mul_right p.hi (gap_big g κ)
  have g2 := Nat.mul_le_mul_right p.hi (gap_big g κ')
  rcases h.apart h' ne with d|d|d
  · exact apartLane (r:=(true,y,((l:ℕ):Time))) (s:=(true,y',((l':ℕ):Time))) d
  · exact apartSmall (r:=(true,y,((l:ℕ):Time))) (s:=(true,y',((l':ℕ):Time))) (free_time (Nat.cast_le.mpr (by omega)))
  · exact (apartSmall (r:=(true,y',((l':ℕ):Time))) (s:=(true,y,((l:ℕ):Time))) (free_time (Nat.cast_le.mpr (by omega)))).symm

/-- The calls of two attempts at different dates. -/
theorem windows {J₁ J₂ : Job} (h : J₁.t+13602*4^J₁.ρ ≤ J₂.t) (G : p.toll w hw o J₁ κ y l) (G' : p.toll w hw o J₂ κ' y' l') :
    ((l+5*p.hi:ℕ):Time) ≤ l' :=
  G.hi.trans ((clk_mono (by
    have : (0:ℝ) < 4^J₂.ρ := by positivity
    linarith)).trans G'.lo)

variable (F : p.Fits J C x)
include F

theorem order {ρ ρ' a a' : ℕ} (ha : a < many (p.quick J) C (2*ρ)) (h : ρ < ρ' ∨ ρ = ρ' ∧ a < a')
    (G : p.toll w hw o (p.job J C x ρ a) κ y l) (G' : p.toll w hw o (p.job J C x ρ' a') κ' y' l') :
    ((l+5*p.hi:ℕ):Time) ≤ l' := by
  refine windows ?_ G G'
  change p.when J C x ρ a+13602*4^ρ ≤ p.when J C x ρ' a'
  rw [←F.next]
  rcases h with h|⟨rfl,h⟩
  · exact Race.Dates.date_scale (by omega) ha
  · exact Race.Dates.date_mono h

theorem order_bridge (h : ρ < p.low) (ha : a < many (p.quick J) C (2*ρ))
    (G : p.toll w hw o (p.job J C x ρ a) κ y l) (G' : p.toll w hw o (p.bridge x) κ' y' l') :
    ((l+5*p.hi:ℕ):Time) ≤ l' := by
  refine windows ?_ G G'
  change p.when J C x ρ a+13602*4^ρ ≤ p.tJ x
  rw [←F.next]
  exact F.till h ha

/-- While no large home is seen, large calls do not meet those of the climb. -/
theorem lonely (h : ρ < p.low) (ha : a < many (p.quick J) C (2*ρ))
    (G : p.toll w hw (p.base x w hw) (p.job J C x ρ a) κ y l) (S : ¬p.stopped x w hw l) (G' : p.large x w hw κ' y' l') :
    (3*p.body':ℤ) ≤ |y-y'| ∨ ((l+5*p.hi:ℕ):Time) ≤ l' ∨ ((l'+5*p.hi:ℕ):Time) ≤ l := by
  by_contra! no
  obtain ⟨n1,n2,n3⟩ := no
  have n2 : l' < l+5*p.hi := by exact_mod_cast n2
  have n3 : l < l'+5*p.hi := by exact_mod_cast n3
  obtain ⟨s,hs,see⟩ := G'.call.shown
  refine S ⟨s,?_,by omega,y',κ',G'.size,see,?_⟩
  · have t0 := F.t₁0
    have h1 : p.clk (p.t₁ x)+(9200*p.hi:ℕ) ≤ l := by
      refine (clk_gap t0 zero_le_one 9200 (by have := Rbig g; norm_num at this ⊢; linarith)).trans ((clk_mono ?_).trans G.lo)
      have := F.from₁ ρ a
      have := four1 ρ
      change p.t₁ x+1 ≤ p.when J C x ρ a+4^ρ
      linarith
    have h2 : (l:Time) ≤ (s:Time)+(9200*p.hi:ℕ) := by exact_mod_cast (by omega : l ≤ s+9200*p.hi)
    exact le_of_add_le_add_right (h1.trans h2)
  · have h1 := job_far F h ha.le G
    have h2 : |(y:ℝ)-y'| ≤ 3*p.body' := by exact_mod_cast n1.le
    have h3 := abs_sub_le (y':ℝ) y (p.base x w hw)
    rw [abs_sub_comm (y':ℝ) y] at h3
    have h4 : (0:ℝ) ≤ p.body' := Nat.cast_nonneg _
    have h5 := mul_le_mul_of_nonneg_right (four1 p.low) h4
    have : |(y':ℝ)-p.base x w hw| ≤ (100000000000*4^p.low)*p.body' := by linarith
    unfold Rad
    exact_mod_cast this

/-- Two wants of a round for the same place and date are the same. -/
theorem plan_single {i : Option (ℕ × ℕ)} {r s : Lift21.Request} (h : p.plan J C x w hw i r) (h' : p.plan J C x w hw i s) (eq : r.2 = s.2) : r = s := by
  obtain ⟨b,y,t⟩ := r
  obtain ⟨b',y',t'⟩ := s
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have ql := F.quickLow
  have hi := p.hi_pos
  suffices b = b' by rw [this]
  rcases i with _|⟨ρ,a⟩
  · obtain ⟨κ,l,e,h⟩ := h
    obtain ⟨κ',l',e',h'⟩ := h'
    obtain rfl : l = l' := by exact_mod_cast e.symm.trans e'
    have clash (h : ((l+5*p.hi:ℕ):Time) ≤ l) : False := by
      have : l+5*p.hi ≤ l := by exact_mod_cast h
      omega
    have pos ρ : 0 < many (p.quick J) C (2*ρ) := Race.Dates.many_pos F.many' _
    cases h with
    | middle ρ a1 a2 a3 =>
      cases h' with
      | middle ρ' b1 b2 b3 =>
        obtain rfl := a3.call.rank_eq b3.call
        rcases lt_trichotomy ρ ρ' with c|rfl|c
        · exact (clash (order F (pos _) (.inl c) a3 b3)).elim
        · rfl
        · exact (clash (order F (pos _) (.inl c) b3 a3)).elim
      | bridge b1 b2 => exact (clash (order_bridge F a2 (pos _) a3 b2)).elim
      | large b1 =>
        obtain rfl := a3.call.rank_eq b1.call
        have := b1.size
        have : κ = ρ ∨ κ+1 = ρ := a3.size
        omega
    | bridge a1 a2 =>
      cases h' with
      | middle ρ' b1 b2 b3 => exact (clash (order_bridge F b2 (pos _) b3 a2)).elim
      | bridge b1 b2 => rfl
      | large b1 =>
        obtain rfl := a2.call.rank_eq b1.call
        have := b1.size
        omega
    | large a1 =>
      cases h' with
      | middle ρ' b1 b2 b3 =>
        obtain rfl := a1.call.rank_eq b3.call
        have := a1.size
        have : κ = ρ' ∨ κ+1 = ρ' := b3.size
        omega
      | bridge b1 b2 =>
        obtain rfl := a1.call.rank_eq b2.call
        have := a1.size
        omega
      | large b1 =>
        obtain rfl := a1.call.rank_eq b1.call
        rfl
  · obtain ⟨κ,l,e,_,_,h,_,h2⟩ := h
    obtain ⟨κ',l',e',_,_,h',_,h2'⟩ := h'
    obtain rfl : l = l' := by exact_mod_cast e.symm.trans e'
    obtain rfl := h.call.rank_eq h'.call
    rw [h2,h2']

theorem plan_narrow {i : Option (ℕ × ℕ)} {r s : Lift21.Request} (h : p.plan J C x w hw i r) (h' : p.plan J C x w hw i s) (ne : r ≠ s) :
    Disjoint (atSite (installed g).plan p.n r.2.1 r.2.2) (atSite (installed g).plan p.n s.2.1 s.2.2) := by
  have ne' : r.2 ≠ s.2 := fun e => ne (plan_single F h h' e)
  obtain ⟨b,y,t⟩ := r
  obtain ⟨b',y',t'⟩ := s
  obtain ⟨κ,l,rfl,c,_⟩ := plan_place F h
  obtain ⟨κ',l',rfl,c',_⟩ := plan_place F h'
  exact calls_free c c' fun e => ne' (by obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; rfl)

theorem climb_free {ρ a : ℕ} {r s : Lift21.Request} (h : p.plan J C x w hw (some (ρ,a)) r) (h' : p.plan J C x w hw none s) :
    Disjoint (exposure (installed g).plan p.n r) (exposure (installed g).plan p.n s) := by
  obtain ⟨b,y,t⟩ := r
  obtain ⟨b',y',t'⟩ := s
  obtain ⟨κ,l,rfl,a1,a2,a3,a4,_⟩ := h
  obtain ⟨κ',l',rfl,h'⟩ := h'
  have ql := F.quickLow
  cases h' with
  | middle ρ' b1 b2 b3 => exact free_time (order F a2 (.inl (by omega)) a3 b3)
  | bridge b1 b2 => exact free_time (order_bridge F (by omega) a2 a3 b2)
  | large b1 =>
    rcases lonely F (by omega) a2 a3 a4 b1 with d|d|d
    · exact free_place d
    · exact free_time d
    · exact (free_time d).symm

/-- The wants of different rounds do not meet. -/
theorem plan_apart {i j : Option (ℕ × ℕ)} (ne : i ≠ j) {r s : Lift21.Request} (h : p.plan J C x w hw i r) (h' : p.plan J C x w hw j s) :
    Disjoint (exposure (installed g).plan p.n r) (exposure (installed g).plan p.n s) := by
  rcases i with _|⟨ρ,a⟩ <;> rcases j with _|⟨ρ',a'⟩
  · exact (ne rfl).elim
  · exact (climb_free F h' h).symm
  · exact climb_free F h h'
  obtain ⟨b,y,t⟩ := r
  obtain ⟨b',y',t'⟩ := s
  obtain ⟨κ,l,rfl,a1,a2,a3,_⟩ := h
  obtain ⟨κ',l',rfl,b1,b2,b3,_⟩ := h'
  rcases lt_trichotomy ρ ρ' with c|rfl|c
  · exact free_time (order F a2 (.inl c) a3 b3)
  · rcases lt_trichotomy a a' with c|rfl|c
    · exact free_time (order F a2 (.inr ⟨rfl,c⟩) a3 b3)
    · exact (ne rfl).elim
    · exact (free_time (order F b2 (.inr ⟨rfl,c⟩) b3 a3)).symm
  · exact (free_time (order F b2 (.inl c) b3 a3)).symm
end meet
end Spot
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Spot.plan_past
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Spot.plan_narrow
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Spot.plan_apart
