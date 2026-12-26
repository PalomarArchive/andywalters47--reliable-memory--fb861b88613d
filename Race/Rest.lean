module

public import Race.Count
public import Race.Crest
public import Race.Tint

/-! §21.11. The finish of a block: when no large call is answered badly, only the chosen homes toss 1, and a home with almost all
digits leads to more digits than there are. -/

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

theorem body_wide (e : Round g) (c : ℤ) (i : Address e.j.s) : |body e.j c i.val-c| ≤ 3*big (installed g).plan e.j.n := by
  have n := i.property
  rw [Set.mem_Ico] at n
  have B0 := (unitB e).1
  have eq : (e.j.s.Q:ℤ)*e.j.s.B = big (installed g).plan e.j.n := by exact_mod_cast (limits e.j.s).1.symm
  have c0 : 0 ≤ center e.j.s ∧ center e.j.s ≤ (e.j.s.Q:ℤ) := by unfold center; omega
  rw [←eq,←mul_assoc,show body e.j c i.val-c = (i.val-center e.j.s)*e.j.s.B by unfold body; ring,abs_mul,abs_of_pos B0]
  refine mul_le_mul_of_nonneg_right ?_ B0.le
  rw [abs_le]
  constructor <;> omega

theorem Lull.raise {e : Round g} {o : ℤ} {τ τ' D : ℕ} {hot : ℕ → ℤ} {m : ℕ → Time} {θ₀ θ₁ : Time} (F : Lull e o τ D hot m θ₀ θ₁) (h : τ ≤ τ') :
    Lull e o τ' D hot m θ₀ θ₁ :=
  ⟨F.wide,F.small,F.place,F.cap,F.dyed,fun ρ a => F.mono ρ (h.trans a),F.last,fun ρ a => F.only ρ (h.trans a)⟩

namespace Spot
variable {p : Spot g} {J C : ℕ} {x : ℝ} {w : Sample (installed g).base} {hw : w ∈ p.waits} {κ l ρ a : ℕ} {y o : ℤ}

/-- The home which is to win at the size κ. -/
def hot (p : Spot g) (x : ℝ) (w : Sample (installed g).base) (hw : w ∈ p.waits) (κ : ℕ) : ℤ :=
  if κ = p.low then p.hero w hw (p.base x w hw) (p.bridge x) else p.champ x w hw κ

/-- No want of the round i is answered. -/
def Silent (p : Spot g) (J C : ℕ) (x : ℝ) (w : Sample (installed g).base) (hw : w ∈ p.waits) (i : Option (ℕ × ℕ)) : Prop :=
  ∀ r, p.plan J C x w hw i r → ¬Lift21.reading p.n p.tr (installed g).orbit w r

theorem stage_le (_F : p.Fits J C x) (_h : κ ≤ p.top) {t : ℝ} (t0 : 0 ≤ t) (d : ℝ) (hd : 1065*4^κ ≤ d) :
    p.clk t + (Life.stage p κ+p.hi:ℕ) ≤ p.clk (t+d) := by
  have R := Rbig g
  have four := four1 κ
  have := clk_gap (p:=p) t0 (by linarith : 0 ≤ d) (133*((installed g).plan.R*4^κ)+1) (by
    push_cast
    have := mul_le_mul_of_nonneg_right hd (by positivity : (0:ℝ) ≤ (installed g).plan.R)
    have : (8:ℝ) ≤ 4^κ*(installed g).plan.R := by nlinarith
    linarith)
  rw [show Life.stage p κ+p.hi = (133*((installed g).plan.R*4^κ)+1)*p.hi by unfold Life.stage; ring]
  exact this

theorem lag_eq (p : Spot g) (w : Sample (installed g).base) (hw : w ∈ p.waits) : lag (p.round w hw) = ((200*((installed g).plan.R*4^p.top)*p.hi:ℕ):Time) := by
  unfold lag
  push_cast
  rfl

theorem lag_le {t : ℝ} (t0 : 0 ≤ t) (n : ℕ) {d : ℝ} (hd : n*p.lagU ≤ d) : p.clk t + n*lag (p.round w hw) ≤ p.clk (t+d) := by
  have L : 0 < p.lagU := by unfold lagU; positivity
  have := clk_gap (p:=p) t0 (le_trans (by positivity) hd) (n*(200*((installed g).plan.R*4^p.top))) (by
    push_cast
    have := mul_le_mul_of_nonneg_right hd (by positivity : (0:ℝ) ≤ (installed g).plan.R)
    unfold lagU at this
    linarith)
  rw [lag_eq]
  refine le_trans (le_of_eq ?_) this
  push_cast; ring

section
variable (F : p.Fits J C x)
include F

omit F in
theorem pow_top (_F : p.Fits J C x) (h : κ ≤ p.top) : (1600:ℝ)*4^κ ≤ p.lagU := by
  unfold lagU
  have : (4:ℝ)^κ ≤ 4^p.top := pow_le_pow_right₀ (by norm_num) h
  linarith

omit F in
theorem lag0 (_F : p.Fits J C x) : 0 < p.lagU := by unfold lagU; positivity

theorem mile_mono {κ κ' : ℕ} (h : κ ≤ κ') : p.mile x κ ≤ p.mile x κ' := by
  have := lag0 F
  unfold mile
  have h : (κ:ℝ) ≤ κ' := by exact_mod_cast h
  have := mul_le_mul_of_nonneg_right (by linarith : 100+10*((κ:ℝ)-p.low) ≤ 100+10*((κ':ℝ)-p.low)) this.le
  linarith

omit F in
theorem mile_succ (_F : p.Fits J C x) (κ : ℕ) : p.mile x (κ+1) = p.mile x κ+10*p.lagU := by unfold mile; push_cast; ring

theorem mile_low (h : p.low < κ) : x + 110*p.lagU ≤ p.mile x κ := by
  refine le_trans (le_of_eq ?_) (mile_mono F h)
  unfold mile; push_cast; ring

omit F in
theorem far_wide (_F : p.Fits J C x) (k : ℕ) (h : |(y:ℝ)-o| ≤ r*p.body') (hr : r ≤ 500000000000*4^p.low) : |y-o| ≤ (farOf (p.round w hw) p.wide k:ℤ)*p.body' := by
  have h1 : (p.wide:ℝ) ≤ farOf (p.round w hw) p.wide k := by
    exact_mod_cast (by have := farOf_start (e:=p.round w hw) (D:=p.wide) k; omega : p.wide ≤ _)
  unfold wide at h1
  push_cast at h1
  have : |(y:ℝ)-o| ≤ (farOf (p.round w hw) p.wide k:ℝ)*p.body' := h.trans (mul_le_mul_of_nonneg_right (hr.trans h1) (Nat.cast_nonneg _))
  exact_mod_cast this

theorem hot_near (_h : p.low ≤ κ) : |p.hot x w hw κ-p.base x w hw| ≤ (farOf (p.round w hw) p.wide κ:ℤ)*p.body' := by
  unfold hot
  split
  · have h1 : |((p.hero w hw (p.base x w hw) (p.bridge x):ℤ):ℝ)-p.star w hw (p.base x w hw) (p.bridge x)| ≤ 24008*4^p.low*p.body' := by
      rcases pickOr_or (fun c => p.sees w hw c (rank (p.bridge x).ρ) (p.clk ((p.bridge x).t+3201*4^(p.bridge x).ρ)) ∧
        |(c:ℝ)-p.star w hw (p.base x w hw) (p.bridge x)| ≤ 24008*4^(p.bridge x).ρ*p.body') (p.star w hw (p.base x w hw) (p.bridge x)) with h|h
      · exact h.2
      · unfold hero
        rw [h,sub_self,abs_zero]; positivity
    have h2 : |((p.star w hw (p.base x w hw) (p.bridge x):ℤ):ℝ)-p.base x w hw| ≤ (2*p.Rad)*p.body' := star_close (J:=p.bridge x) (by
      change (0:ℝ) ≤ 2*p.Rad; positivity)
    have h3 := abs_sub_le ((p.hero w hw (p.base x w hw) (p.bridge x):ℤ):ℝ) (p.star w hw (p.base x w hw) (p.bridge x)) (p.base x w hw)
    refine far_wide (r:=24008*4^p.low+2*p.Rad) F κ (by linarith) ?_
    unfold Rad; push_cast
    have := four1 p.low
    linarith
  · rcases pickOr_or (fun c => p.sees w hw c (rank κ) (p.clk (p.mile x κ)) ∧
      |c-p.base x w hw| ≤ (farOf (p.round w hw) p.wide κ:ℤ)*p.body') (p.base x w hw) with h|h
    · exact h.2
    · unfold champ
      rw [h,sub_self,abs_zero]; positivity

/-- The bit of a stage of a large home near by. -/
theorem large_bit (seed : Seeded) (S : p.Silent J C x w hw none) {L : Life (p.round w hw)} {t : Time} (lo : (↑(L.b+1):Time) ≤ t)
    (from' : p.clk (x+p.lagU) ≤ t) (cap : t ≤ p.clk (p.ending x)) (ok : L.sound t) (pos : 0 < (L.tag t).start) (young : (L.tag t).start < L.age t)
    (size : p.low < sizeRank (L.tag t).width) (near' : |L.c-p.base x w hw| ≤ 23*big (installed g).plan p.n) :
    ∃ n κ : ℕ, L.b+2 ≤ n ∧ n+80*((p.hi:ℕ):Time) ≤ t ∧ t ≤ n+(Life.stage p (sizeRank (L.tag t).width):ℕ) ∧ L.age n = (L.tag t).start ∧
      (κ = sizeRank (L.tag t).width ∨ κ+1 = sizeRank (L.tag t).width) ∧ κ = sizeRank (L.tag n).width ∧
      (((n+delay (installed g).plan p.n:ℕ)+5*p.hi:ℕ):Time) ≤ t ∧
      ((face (p.round w hw) L.c L.m t).bit = true ↔ p.cheer x w hw κ L.c (n+delay (installed g).plan p.n)) := by
  obtain ⟨n,κ,n1,n2,n3,n4,n5,n6,call,ans⟩ := L.rings seed lo (cap.trans F.endStop) ok pos young
  have six := delay6 p
  have hi' : (((n+delay (installed g).plan p.n:ℕ)+5*p.hi:ℕ):Time) ≤ t := by
    refine le_trans ?_ n2
    exact_mod_cast (by omega : n+delay (installed g).plan p.n+5*p.hi ≤ n+80*p.hi)
  have top : sizeRank (L.tag t).width ≤ p.top := sizeRank_mono (tag_width_le (L:=L) t)
  have base := base_near (x:=x) (w:=w) (hw:=hw)
  have G : p.large x w hw κ L.c (n+delay (installed g).plan p.n) := by
    refine ⟨call,by omega,?_,hi'.trans cap,?_⟩
    · have h1 := stage_le F top F.x0 p.lagU (by have := pow_top F top; have := four1 (sizeRank (L.tag t).width); linarith)
      have h2 : p.clk x+(Life.stage p (sizeRank (L.tag t).width):ℕ) ≤ (n:Time)+(Life.stage p (sizeRank (L.tag t).width):ℕ) := by
        refine le_trans ?_ ((h1.trans from').trans n3)
        push_cast
        exact add_le_add_right le_self_add _
      exact (le_of_add_le_add_right h2).trans (Nat.cast_le.mpr (by omega))
    · have := abs_sub_le L.c (p.base x w hw) (p.post w)
      have := big_pos p
      omega
  have no := S _ (show p.plan J C x w hw none (_,L.c,((n+delay (installed g).plan p.n:ℕ):Time)) from ⟨κ,_,rfl,.large G⟩)
  have b1 : (SelfOrg.start (installed g).plan p.n:Time) ≤ ((n+delay (installed g).plan p.n:ℕ):Time) :=
    (le_self_add.trans F.start).trans G.lo
  have b2 : ((n+delay (installed g).plan p.n:ℕ):Time) ≤ byFinish (installed g).plan p.n :=
    (((Nat.cast_le.mpr (Nat.le_add_right _ _)).trans G.hi).trans F.endStop).trans p.time
  have := (ans b1 b2 _).resolve_left no
  refine ⟨n,κ,n1,n2,n3,n4,n5,n6,hi',?_⟩
  rw [this]
  simp

omit F in
/-- The ground around the first home. -/
theorem dyed_stop (_F : p.Fits J C x) (seed : Seeded) {c : ℤ} (hc : |c-p.base x w hw| ≤ 17*big (installed g).plan p.n) (i : Address (p.round w hw).j.s) :
    Dyed (p.round w hw) (body (p.round w hw).j c i.val) p.stop := by
  have bp := big_pos p
  have b2 := (post_near p w).2
  have b3 := base_near (x:=x) (w:=w) (hw:=hw)
  refine Pressure.stationDyed (e:=p.round w hw) seed ?_
  have h1 := body_wide (p.round w hw) c i
  change |body (p.round w hw).j c i.val-c| ≤ 3*big (installed g).plan p.n at h1
  change |body (p.round w hw).j c i.val-station (installed g) p.n p.x w| ≤ 34*big (installed g).plan p.n
  generalize body (p.round w hw).j c i.val = z at *
  rcases abs_cases (p.post w-station (installed g) p.n p.x w) with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] at b2 <;> rw [abs_le] at * <;> omega

/-- Only the chosen homes toss 1. -/
theorem lull (seed : Seeded) (S : p.Silent J C x w hw none) :
    Lull (p.round w hw) (p.base x w hw) (p.low+1) p.wide (p.hot x w hw) (fun κ => p.clk (p.mile x κ)) (p.clk (x+p.lagU)) (p.clk (p.ending x)) := by
  have L0 := lag0 F
  have low1 := four1 p.low
  have bp := big_pos p
  have b1 := (post_near p w).1
  have b2 := (post_near p w).2
  have b3 := base_near (x:=x) (w:=w) (hw:=hw)
  have wideQ : 800000000000*4^p.low ≤ ((installed g).lev p.n).Q := lowBody p F
  have tall : 10000000000000*4^p.low ≤ ((installed g).lev p.n).Q := by
    have h1 : 4^p.top ≤ 4*(5*((installed g).lev p.n).Q) := pow_rank (by have := reach_modulus ((installed g).lev p.n); omega)
    rw [F.lowEq,pow_add,show (4:ℕ)^24 = 281474976710656 by norm_num] at h1
    omega
  refine ⟨?_,?_,?_,F.capEnd,fun c hc i => ?_,fun ρ _ _ => clk_mono (mile_mono F (Nat.le_succ ρ)),?_,?_⟩
  · change 10^6 ≤ ((installed g).lev p.n).Q
    have : 0 < 4^p.low := by positivity
    omega
  · change 20*p.wide ≤ ((installed g).lev p.n).Q
    unfold wide; omega
  · change |p.base x w hw-p.x| ≤ 45*big (installed g).plan p.n
    rw [abs_le] at *; omega
  · exact (dyed_stop F seed hc i).sooner F.endStop
  · refine clk_mono ?_
    have := F.mileEnd (κ:=p.top+1) le_rfl
    change p.mile x (p.top+1) ≤ p.ending x
    linarith
  intro ρ τρ ρT M t lo θt tm ok young rk one near'
  have ρT : ρ ≤ p.top := ρT
  have capE : t ≤ p.clk (p.ending x) := tm.trans (clk_mono (by have := F.mileEnd (κ:=ρ+1) (by omega); linarith))
  rcases Nat.eq_zero_or_pos (M.tag t).start with zero|pos
  · have := M.bitFirst seed lo (capE.trans F.endStop) ok zero (by omega)
    rw [this] at one; exact absurd one (by decide)
  obtain ⟨n,κ,_,n2,n3,_,n5,_,n7,bit⟩ := large_bit F seed S lo θt capE ok pos young (by omega) near'
  rw [rk] at n3 n5
  have cheer := bit.mp one
  have pT := pow_top F ρT
  have p4 := four1 ρ
  have hi1 : (1:Time) ≤ ((p.hi:ℕ):Time) := by exact_mod_cast p.hi_pos
  -- a call before the date s comes from a stage which ends early
  have soon {s : ℝ} (s0 : 0 ≤ s) (h : ((n:ℕ):Time) ≤ p.clk s) (up : s+2*p.lagU ≤ p.mile x ρ) : t+lag (p.round w hw) < p.clk (p.mile x ρ) := by
    have h1 := stage_le F ρT s0 p.lagU (by linarith)
    have h2 := lag_le (p:=p) (w:=w) (hw:=hw) (t:=s+p.lagU) (by linarith) 1 (d:=p.lagU) (by simp)
    have h3 : t < p.clk (s+p.lagU) := by
      refine lt_of_lt_of_le ?_ h1
      refine (n3.trans (add_le_add_left h _)).trans_lt ?_
      rw [add_lt_add_iff_left]
      exact_mod_cast (by have := p.hi_pos; omega : Life.stage p ρ < Life.stage p ρ+p.hi)
    rw [Nat.cast_one,one_mul] at h2
    refine lt_of_lt_of_le ((add_lt_add_iff_right _).mpr h3) (h2.trans (clk_mono (by linarith)))
  have nl : ((n:ℕ):Time) ≤ ((n+delay (installed g).plan p.n:ℕ):Time) := Nat.cast_le.mpr (by omega)
  rcases cheer with ⟨c1,c2,c3⟩|⟨c1,c2,c3,c4⟩
  · have e : M.c = p.hot x w hw κ := by unfold hot; rw [ite_eq_left c1]; exact c2.2.1
    have ρ1 : ρ = κ+1 := by omega
    refine ⟨by rw [e]; exact (hot_near F c1.ge).trans (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (farOf_mono (by omega))) (Nat.cast_nonneg _)),
      .inl ⟨?_,by rw [e,ρ1]; rfl⟩⟩
    refine soon (s:=p.tJ x+13602*4^p.low) (by have := F.t₁0; unfold tJ; linarith) ((nl.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))).trans c3) ?_
    refine le_trans ?_ (mile_low F τρ)
    unfold tJ t₁
    have := F.lagEq
    linarith
  · have e : M.c = p.hot x w hw κ := by unfold hot; rw [ite_eq_right (by omega)]; exact c4
    refine ⟨by rw [e]; exact (hot_near F c1.le).trans (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (farOf_mono (by omega))) (Nat.cast_nonneg _)),?_⟩
    rcases n5 with rfl|rfl
    · refine .inr ⟨?_,e⟩
      exact ((clk_mono (by linarith)).trans c2).trans ((Nat.cast_le.mpr (Nat.le_add_right _ _)).trans n7)
    · refine .inl ⟨soon (s:=p.mile x κ+8*p.lagU) (by have := mile_low F c1; have := F.x0; linarith) (nl.trans c3) ?_,e⟩
      rw [mile_succ F]; linarith

/-- The finish of a block. -/
theorem finish (seed : Seeded) (S : p.Silent J C x w hw none) (low : p.low < κ) (κT : κ ≤ p.top)
    (st : Stood (p.round w hw) (p.base x w hw) p.wide κ (p.clk (p.mile x κ))) : False := by
  have F₁ := lull F seed S
  have L0 := lag0 F
  have x0 := F.x0
  have top24 := F.lowEq
  refine (F₁.raise (τ':=κ) low).crest (δ:=lag (p.round w hw)) seed κT st ?_ (fun ρ h1 h2 => ?_) (fun ρ h1 h2 P hP some => ?_)
  · have := lag_le (p:=p) (w:=w) (hw:=hw) (t:=x+p.lagU) (by linarith) ((p.top-κ+1)*3+3) (d:=75*p.lagU) (by
      refine mul_le_mul_of_nonneg_right ?_ L0.le
      exact_mod_cast (by omega : (p.top-κ+1)*3+3 ≤ 75))
    refine le_trans (le_of_eq ?_) (this.trans (clk_mono ?_))
    · change _+((p.top-κ+1:ℕ):Time)*(3*lag (p.round w hw))+3*lag (p.round w hw) = _
      push_cast; ring
    · have := mile_low F low
      linarith
  · have h2 : ρ ≤ p.top := h2
    have m0 : 0 ≤ p.mile x ρ := by have := mile_low F (lt_of_lt_of_le low h1); linarith
    have a1 := lag_le (p:=p) (w:=w) (hw:=hw) m0 1 (d:=p.lagU) (by simp)
    have a2 := clk_gap (p:=p) (t:=p.mile x ρ+p.lagU) (d:=7*p.lagU) (by linarith) (by linarith) (1300*((installed g).plan.R*4^ρ)) (by
      have := mul_le_mul_of_nonneg_right (pow_top F h2) (by positivity : (0:ℝ) ≤ (installed g).plan.R)
      push_cast; linarith [(by positivity : (0:ℝ) ≤ 4^ρ*(installed g).plan.R)])
    rw [Nat.cast_one,one_mul] at a1
    change p.clk (p.mile x ρ)+lag (p.round w hw)+((1300*((installed g).plan.R*4^ρ):ℕ):Time)*((p.hi:ℕ):Time) ≤ p.clk (p.mile x (ρ+1))
    rw [←Nat.cast_mul]
    refine (add_le_add_left a1 _).trans (a2.trans (clk_mono ?_))
    rw [mile_succ F]; linarith
  · subst hP
    have h2 : ρ ≤ p.top := h2
    have lowρ : p.low < ρ := lt_of_lt_of_le low h1
    have m1 := mile_low F lowρ
    have m0 : 0 ≤ p.mile x ρ := by linarith
    obtain ⟨L₀,l1,l2,l3,l4⟩ := some
    obtain ⟨⟨L,eq,lo,ok,rk⟩,near'⟩ : p.sees w hw (p.champ x w hw ρ) (rank ρ) (p.clk (p.mile x ρ)) ∧
        |p.champ x w hw ρ-p.base x w hw| ≤ (farOf (p.round w hw) p.wide ρ:ℤ)*p.body' :=
      pickOr_spec (P:=fun c => p.sees w hw c (rank ρ) (p.clk (p.mile x ρ)) ∧ |c-p.base x w hw| ≤ (farOf (p.round w hw) p.wide ρ:ℤ)*p.body')
        ⟨L₀.c,⟨L₀,rfl,l1,l2,l3⟩,l4⟩
    refine ⟨L,⟨lo,ok,rk,by rw [eq]; exact near'⟩,by unfold hot; rw [ite_eq_right (by omega)]; exact eq,?_⟩
    rintro u ⟨u0,u1⟩ oku rku old young
    have a2 := clk_gap (p:=p) (t:=p.mile x ρ+p.lagU) (d:=6.6*p.lagU) (by linarith) (by linarith) (1300*((installed g).plan.R*4^ρ)) (by
      have := mul_le_mul_of_nonneg_right (pow_top F h2) (by positivity : (0:ℝ) ≤ (installed g).plan.R)
      push_cast; linarith [(by positivity : (0:ℝ) ≤ 4^ρ*(installed g).plan.R)])
    have a1 := lag_le (p:=p) (w:=w) (hw:=hw) m0 1 (d:=p.lagU) (by simp)
    rw [Nat.cast_one,one_mul] at a1
    have u2 : u ≤ p.clk (p.mile x ρ+8*p.lagU) := by
      refine u1.trans ?_
      change p.clk (p.mile x ρ)+lag (p.round w hw)+((1300*((installed g).plan.R*4^ρ):ℕ):Time)*((p.hi:ℕ):Time) ≤ _
      rw [←Nat.cast_mul]
      exact (add_le_add_left a1 _).trans (a2.trans (clk_mono (by linarith)))
    have capE : u ≤ p.clk (p.ending x) := u2.trans (clk_mono (by have := F.mileEnd (κ:=ρ+1) (by omega); rw [mile_succ F] at this; linarith))
    have capS := capE.trans F.endStop
    have σu : p.clk (p.mile x ρ) ≤ u := le_self_add.trans u0
    -- the age grows between
    have okσ := oku.earlier u0
    have capσ := u0.trans capS
    have wσ : (L.tag (p.clk (p.mile x ρ)+lag (p.round w hw))).width < 4^ρ := by
      refine (L.width_mono seed (lo.trans le_self_add) u0 capS oku).trans_lt ?_
      rw [←rku]; exact sizeRank_le.mp le_rfl
    have half : p.clk (p.mile x ρ+p.lagU/2)+((200*((installed g).plan.R*4^p.top)/4*p.hi:ℕ):Time) ≤ p.clk (p.mile x ρ)+lag (p.round w hw) := by
      rw [←NNReal.coe_le_coe,lag_eq]
      push_cast
      rw [clk_coe m0,clk_coe (by linarith)]
      have h1 : ((200*((installed g).plan.R*4^p.top)/4:ℕ):ℝ) ≤ 50*((installed g).plan.R*4^p.top) := by
        refine (Nat.cast_div_le).trans (le_of_eq ?_)
        push_cast; ring
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ p.hi)
      have h3 : p.lagU/2*p.beat = 100*((installed g).plan.R*4^p.top)*p.hi := by unfold lagU beat; ring
      have : (0:ℝ) ≤ (installed g).plan.R*4^p.top*p.hi := by positivity
      linarith
    have piece {a : Time} (b1 : (↑(L.b+1):Time) ≤ a) (b2 : a ≤ p.clk (p.mile x ρ)+lag (p.round w hw))
        (same : L.age (p.clk (p.mile x ρ)+lag (p.round w hw)) ≤ L.age a) : p.clk (p.mile x ρ+p.lagU/2) < a := by
      have sl := L.slow seed b1 b2 capσ okσ
      by_contra! no
      have h1 : p.clk (p.mile x ρ)+lag (p.round w hw) ≤ p.clk (p.mile x ρ+p.lagU/2)+((132*(2*4^ρ+4)*p.hi:ℕ):Time) := by
        refine sl.trans (add_le_add no ?_)
        change _*((p.hi:ℕ):Time) ≤ _
        rw [Nat.cast_mul (132*(2*4^ρ+4))]
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) zero_le
        omega
      have h6 := le_of_add_le_add_left (half.trans h1)
      have h3 : 200*((installed g).plan.R*4^p.top)/4*p.hi ≤ 132*(2*4^ρ+4)*p.hi := by exact_mod_cast h6
      have h4 := Nat.le_of_mul_le_mul_right h3 p.hi_pos
      have big : 10^30 ≤ (installed g).plan.R := vast' g
      have h5 : 10^30*4^ρ ≤ (installed g).plan.R*4^p.top := Nat.mul_le_mul big (Nat.pow_le_pow_right (by norm_num) h2)
      have : 0 < 4^ρ := by positivity
      omega
    have pos : 0 < (L.tag u).start := by
      by_contra! z
      have := piece lo le_self_add (by omega)
      exact absurd this (not_lt.mpr (clk_mono (by linarith)))
    have near₂ : |L.c-p.base x w hw| ≤ 17*big (installed g).plan p.n := F₁.mid h2 (by rw [eq]; exact near')
    obtain ⟨n,κ',n1,n2,n3,n4,n5,n6,n7,bit⟩ := large_bit F seed S (lo.trans σu)
      ((clk_mono (by linarith)).trans σu) capE oku pos young (by omega) (near₂.trans (by have := big_pos p; omega))
    have lon : (↑(L.b+1):Time) ≤ n := Nat.cast_le.mpr (by omega)
    have nu : (n:Time) ≤ u := le_self_add.trans n2
    have late : p.clk (p.mile x ρ+p.lagU/2) ≤ n := by
      rcases le_total (p.clk (p.mile x ρ)+lag (p.round w hw)) (n:Time) with h|h
      · exact (le_self_add.trans half).trans h
      · exact (piece lon h (by rw [n4]; exact old)).le
    have rk' : sizeRank (L.tag (p.clk (p.mile x ρ))).width = ρ := rk
    have full : κ' = ρ := by
      have := sizeRank_mono (L.width_mono seed lo ((clk_mono (by linarith)).trans late) (nu.trans capS) (oku.earlier nu))
      omega
    refine bit.mpr (.inr ⟨by omega,?_,?_,by rw [full]; exact eq⟩)
    · rw [full]; exact late.trans (Nat.cast_le.mpr (by omega))
    · rw [full]; exact ((Nat.cast_le.mpr (Nat.le_add_right _ _)).trans n7).trans u2
end
end Spot
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Spot.lull
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Spot.finish
