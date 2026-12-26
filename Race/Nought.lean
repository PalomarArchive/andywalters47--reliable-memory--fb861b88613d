module

public import Race.Block

/-! §21.11. A block cannot have a silent finish and a silent round of each scale of the climb. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
noncomputable section

namespace Pressure
open Control Trio
open Ten (Input)
open Race.Dates (many spent)
variable {g : Goal}

namespace Spot
variable {p : Spot g} {J C : ℕ} {x : ℝ} {w : Sample (installed g).base} {hw : w ∈ p.waits} {κ l ρ a : ℕ} {y o : ℤ}

theorem spread_eq : ((Race.Follow.spread 1200:ℕ):ℝ) = 24008 := by norm_num [Race.Follow.spread]

section
variable (F : p.Fits J C x)
include F

/-- A home which can be followed, for the climb. -/
theorem keeps (seed : Seeded) {K : ℕ} {z₀ t₀ T : ℝ} (KT : (2:ℝ)^K ≤ 4^p.low) (T1 : T ≤ p.ending x) (t0 : x+80*p.lagU ≤ t₀)
    (room : ∀ y : ℝ, |y-z₀| ≤ 384128*(T-t₀)+600000*4^p.low → central (p.round w hw) y) :
    ∀ k ≤ K, ∀ z t t', (ladder (p.round w hw)).home k z t → |z-z₀| ≤ 384128*((t-t₀)+2^k)+96032*2^k → t₀ ≤ t → t ≤ t' →
      t' ≤ t+19200*2^k → t' ≤ T →
        (∃ k' y, k ≤ k' ∧ k' ≤ K ∧ (ladder (p.round w hw)).home k' y t' ∧ |y-z| ≤ 96032*2^k') ∨
          (ladder (p.round w hw)).tall K 96032 (armFar (p.round w hw)) z t t' := by
  intro k kK z t t' h near' h1 h2 h3 h4
  have L0 := lag0 F
  have lagq := F.lagEq
  have p4 := four1 p.low
  have x0 := F.x0
  have k2 : (2:ℝ)^k ≤ 2^K := pow_le_pow_right₀ (by norm_num) kK
  have := Race.Link.keep (laws seed (capL (w:=w) (hw:=hw) F)) (f:=armFar (p.round w hw)) (fun j _ => armFar_run j) 3 kK h
    (by push_cast; linarith) (fun y hy => room y (by
      have := abs_sub_le y z z₀
      rw [spread_eq] at hy; push_cast at hy; linarith)) h2 (by push_cast; linarith) (h4.trans T1)
  rw [spread_eq,show ((3+1:ℕ):ℝ)*24008 = 96032 by norm_num] at this
  exact this

omit F in
/-- A large home which began not long ago is one of those the block can begin with. -/
theorem big_giant (_F : p.Fits J C x) {k : ℕ} {y s : ℝ} (b : (ladder (p.round w hw)).big k y s) (up : 2*p.low ≤ k) (s0 : p.t₁ x-4^p.low ≤ s) (s1 : s ≤ p.t₁ x)
    (near' : |y*p.body'-p.post w| ≤ 7*(big (installed g).plan p.n:ℝ)) : ∃ c, p.giant x w hw c := by
  obtain ⟨i,_,dig,rfl,si,ei⟩ := b
  have dig : 2*sizeRank i.size = k := dig
  have si : (i.n:ℝ)/p.beat ≤ s := by rw [←unit_eq (hw:=hw)]; exact si
  have ei : s ≤ (i.n:ℝ)/p.beat+5*(1200:ℕ)*2^k := by rw [←unit_eq (hw:=hw)]; exact ei
  rw [←dig,two_four] at ei
  push_cast at ei
  have low : p.low ≤ sizeRank i.size := by omega
  have : (4:ℝ)^p.low ≤ 4^sizeRank i.size := pow_le_pow_right₀ (by norm_num) low
  refine ⟨i.L.c,⟨i.n,sizeRank i.size,low,⟨i.L,rfl,Nat.cast_le.mpr i.lo,i.ok,rfl⟩,?_,?_⟩,?_⟩
  · rw [←nat_clk (p:=p) i.n]; exact clk_mono (by linarith)
  · rw [←nat_clk (p:=p) i.n]; exact clk_mono (by linarith)
  · have e : (homes (p.round w hw)).site i*p.body' = i.L.c := by
      change (i.L.c:ℝ)/(p.body':ℝ)*p.body' = _
      exact div_mul_cancel₀ _ body_pos.ne'
    rw [e] at near'
    exact_mod_cast near'

/-- The block has a home to begin with. -/
theorem begins (seed : Seeded) : (∃ c, p.giant x w hw c) ∨ ∃ c, p.small x w hw c := by
  have L0 := lag0 F
  have lagq := F.lagEq
  have p4 := four1 p.low
  have x0 := F.x0
  have R := Rbig g
  have H := hiR (p:=p)
  have U := beat_pos (p:=p)
  have bp : (0:ℝ) < big (installed g).plan p.n := by exact_mod_cast big_pos p
  have t10 := F.t₁0
  have lowpos : 1 ≤ p.low ∨ p.low = 0 := by omega
  have Q0 : (((installed g).lev p.n).Q:ℝ) ≤ 57000000000000*4^p.low := by
    have h1 : 5*((installed g).lev p.n).Q < 4^p.top := sizeRank_le.mp le_rfl
    have : (5*((installed g).lev p.n).Q:ℝ) < 4^p.top := by exact_mod_cast h1
    rw [F.top4] at this
    linarith
  have h2 : ((800000000000*4^p.low:ℕ):ℝ) ≤ ((installed g).lev p.n).Q := Nat.cast_le.mpr (lowBody p F)
  have h6 := mul_le_mul_of_nonneg_right h2 (body_pos (p:=p)).le
  have h3 : (big (installed g).plan p.n:ℝ) = (((installed g).lev p.n).Q:ℝ)*p.body' := by rw [big_eq]; push_cast; rfl
  push_cast at h6
  rw [←h3] at h6
  -- a home shortly before the first date
  have ts0 : 0 ≤ p.t₁ x-4^p.low/2 := by unfold t₁; linarith
  have capE : p.clk (p.t₁ x) ≤ p.clk (p.ending x) := clk_mono (by unfold t₁ ending; linarith)
  have g1 : p.clk (p.t₁ x-4^p.low/2)+(20000*p.hi:ℕ) ≤ p.clk (p.t₁ x-4^p.low/4) := by
    refine (clk_gap ts0 (d:=4^p.low/4) (by positivity) 20000 ?_).trans (clk_mono (by linarith))
    push_cast
    have := mul_le_mul_of_nonneg_right p4 (by positivity : (0:ℝ) ≤ (installed g).plan.R)
    linarith
  obtain ⟨L,a,lo,a1,a2,ok,near'⟩ := seedAt (e:=p.round w hw) (z:=p.post w) (t:=p.clk (p.t₁ x-4^p.low/2)) seed
    (by
      have := (post_near p w).2
      change |p.post w-station (installed g) p.n p.x w| ≤ 20*big (installed g).plan p.n
      have := big_pos p
      omega)
    ((le_self_add.trans F.start).trans (clk_mono (by unfold t₁; linarith)))
    (by
      refine le_trans (add_le_add_left ?_ _) F.capEnd
      refine le_trans (le_of_eq ?_) (g1.trans ((clk_mono (by linarith)).trans capE))
      push_cast; rfl)
  have a1 : a ≤ p.clk (p.t₁ x-4^p.low/4) := le_trans (a1.trans (le_of_eq (by push_cast; rfl))) g1
  set s : ℝ := (a:ℝ)/p.beat with hs
  have sa : p.clk s = a := by
    unfold clk; rw [hs,div_mul_cancel₀ _ U.ne',Real.toNNReal_coe]
  have s1 : s ≤ p.t₁ x-4^p.low/4 := by
    rw [hs,div_le_iff₀ U,←clk_coe (by linarith)]; exact_mod_cast a1
  have s0 : 0 ≤ s := by positivity
  have s2 : p.t₁ x-4^p.low ≤ s := by
    have h : ((p.clk (p.t₁ x-4^p.low/2):Time):ℝ) ≤ a+37500*((installed g).lev p.n).Q*p.hi := by
      have : p.clk (p.t₁ x-4^p.low/2) ≤ a+((37500*((installed g).lev p.n).Q:ℕ):Time)*((p.hi:ℕ):Time) := a2
      exact_mod_cast this
    rw [clk_coe ts0] at h
    have h' : 37500*(((installed g).lev p.n).Q:ℝ)*p.hi ≤ 4^p.low/2*p.beat := by
      unfold beat
      have i1 : 37500*(((installed g).lev p.n).Q:ℝ) ≤ 4^p.low/16*(installed g).plan.R := by
        have := mul_le_mul_of_nonneg_left R (by positivity : (0:ℝ) ≤ 4^p.low/16)
        linarith
      have := mul_le_mul_of_nonneg_right i1 (by linarith : (0:ℝ) ≤ p.hi)
      linarith
    rw [hs,le_div_iff₀ U]
    linarith
  have capA : p.clk s ≤ p.stop := (clk_mono (by linarith)).trans (capE.trans F.endStop)
  have near₀ : |(L.c:ℝ)-p.post w| ≤ 4*(big (installed g).plan p.n:ℝ) := by exact_mod_cast near'
  have see : p.sees w hw L.c (rank (sizeRank (L.tag a).width)) (p.clk s) := by rw [sa]; exact ⟨L,rfl,lo,ok,rfl⟩
  have home := see.home seed capA s0
  -- armspan
  have arms (k : ℕ) : (armFar (p.round w hw) k)*p.body' ≤ 2.6*(big (installed g).plan p.n:ℝ) := by
    have h1 : armOf (p.round w hw) (21*4^(k/2)) ≤ 5*((installed g).lev p.n).Q/2 := min_le_right _ _
    have h2 : ((armOf (p.round w hw) (21*4^(k/2)):ℕ):ℝ) ≤ 5*((installed g).lev p.n).Q/2 := by
      refine (Nat.cast_le.mpr h1).trans (Nat.cast_div_le.trans (le_of_eq ?_))
      push_cast; rfl
    unfold armFar
    have h7 : (1:ℝ) ≤ 0.1*((installed g).lev p.n).Q := by
      push_cast at *
      linarith
    rw [h3,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) body_pos.le
  have bpos : (0:ℝ) ≤ 4^p.low*p.body' := by have := body_pos (p:=p); positivity
  rcases Nat.lt_or_ge (sizeRank (L.tag a).width) p.low with less|more
  swap
  · refine .inl (big_giant F (home_big F seed home) (by omega) s2 (by linarith) ?_)
    rw [div_mul_cancel₀ _ body_pos.ne']
    linarith
  have K2 : (2:ℝ)^(2*p.low-1) ≤ 4^p.low := by rw [←two_four]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have K0 : (0:ℝ) < 2^(2*p.low-1) := by positivity
  have post42 := (post_near p w).1
  have pv : |(p.post w:ℝ)-p.x| ≤ 35*(big (installed g).plan p.n:ℝ) := by exact_mod_cast post42
  -- distances from the seed
  have back {y : ℝ} {r : ℝ} (h : |y-(L.c:ℝ)/p.body'| ≤ r) : |y*p.body'-p.post w| ≤ r*p.body'+4*(big (installed g).plan p.n:ℝ) := by
    have h1 : |y*p.body'-(L.c:ℝ)| ≤ r*p.body' := by
      rw [←dist_iff,mul_div_cancel_right₀ _ body_pos.ne']; exact h
    have := abs_sub_le (y*p.body') (L.c:ℝ) (p.post w)
    linarith
  have hold := Race.Ascent.hold (K:=2*p.low-1) (A:=13602) (L:=19200) (D:=96032) (E:=384128) (T:=p.t₁ x) (reach:=armFar (p.round w hw))
    (z₀:=(L.c:ℝ)/p.body') (t₀:=s) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (keeps (w:=w) (hw:=hw) F seed K2 (by unfold t₁ ending; linarith) (by unfold t₁ at s2; linarith) (fun y hy => by
      have h1 := back hy
      have h4 : (384128*(p.t₁ x-s)+600000*4^p.low)*p.body' ≤ (1000000*4^p.low)*p.body' :=
        mul_le_mul_of_nonneg_right (by linarith) body_pos.le
      change |y*p.body'-(p.x:ℝ)| ≤ 63*(big (installed g).plan p.n:ℝ)
      have := abs_sub_le (y*p.body') (p.post w:ℝ) p.x
      linarith))
    home (by omega) (t:=p.t₁ x) (by linarith) le_rfl
  rcases hold with ⟨k,y,_,now,d⟩|⟨k,y,r,b,up,r0,r1,d⟩
  · obtain ⟨c,ρ,_,rfl,see'⟩ := home_sees seed (capE.trans F.endStop) now
    refine .inr ⟨c,see'.weaken fun _ _ _ => trivial,?_⟩
    have h1 := back d
    rw [div_mul_cancel₀ _ body_pos.ne'] at h1
    have h4 : (384128*(p.t₁ x-s+2^(2*p.low-1))+2*96032*2^(2*p.low-1))*p.body' ≤ (1000000*4^p.low)*p.body' :=
      mul_le_mul_of_nonneg_right (by linarith) body_pos.le
    have : |(c:ℝ)-p.post w| ≤ 7*(big (installed g).plan p.n:ℝ) := by linarith
    exact_mod_cast this
  · refine .inl (big_giant F b (by omega) (s2.trans r0) r1 ?_)
    have h1 := back d
    have h4 : (384128*(r-s+2^(2*p.low-1))+2*96032*2^(2*p.low-1))*p.body' ≤ (1000000*4^p.low)*p.body' :=
      mul_le_mul_of_nonneg_right (by linarith) body_pos.le
    have := arms k
    rw [add_mul] at h1
    linarith

/-- A large home seen near the first one. -/
theorem seen_large (seed : Seeded) (S : p.Silent J C x w hw none) {t : ℝ} {c : ℤ} (up : p.low ≤ κ) (h : p.sees w hw c (rank κ) (p.clk t))
    (t0 : p.t₁ x-6002*4^κ ≤ t) (t1 : t ≤ p.tJ x) (near' : |c-p.base x w hw| ≤ (p.Rad:ℤ)*p.body') : False := by
  have L0 := lag0 F
  have x0 := F.x0
  have p4 := four1 p.low
  have top : κ ≤ p.top := by
    obtain ⟨L,_,_,_,rk⟩ := h
    rw [←rk]; exact sizeRank_mono (tag_width_le (L:=L) _)
  have pT := pow_top F top
  have t2 : x+80*p.lagU ≤ t := by unfold t₁ at t0; linarith
  have home := h.home seed (((clk_mono t1).trans (tJ_end F)).trans F.endStop) (by linarith)
  have d : |(c:ℝ)/p.body'-(p.base x w hw:ℝ)/p.body'| ≤ 100000000000*4^p.low := by
    rw [dist_iff]
    unfold Rad at near'
    exact_mod_cast near'
  rcases Nat.eq_or_lt_of_le up with e|more
  · subst e
    exact lands F seed S home t0 t1 (by linarith)
  · refine rises F seed S (r:=100000000000*4^p.low) (home_big F seed home) (by omega) t2 (by linarith) ?_ (by linarith)
    have : 0 ≤ armFar (p.round w hw) (2*κ) := by unfold armFar; positivity
    linarith

/-- An attempt of a scale below the finish, in the form of the climb. -/
theorem tried (seed : Seeded) {K i a : ℕ} (hK : K+1 = 2*p.low) (iK : i ≤ K) (ha : a < many (p.quick J) C i)
    (good : ∀ ρ, i = 2*ρ → Clean w hw (p.base x w hw) (p.job J C x ρ a))
    (found : ∃ z, (ladder (p.round w hw)).home i z (Race.Dates.date (p.quick J) C (p.t₁ x) i a) ∧
      |z-(p.base x w hw:ℝ)/p.body'| ≤ 384128*((Race.Dates.date (p.quick J) C (p.t₁ x) i a-p.t₁ x)+2^i)+96032*2^i) :
    ∃ z, (ladder (p.round w hw)).home i z (Race.Dates.date (p.quick J) C (p.t₁ x) i a) ∧
      |z-(p.base x w hw:ℝ)/p.body'| ≤ 384128*((Race.Dates.date (p.quick J) C (p.t₁ x) i a-p.t₁ x)+2^i)+96032*2^i ∧
      ((∃ k' y, i < k' ∧ k' ≤ K ∧ (ladder (p.round w hw)).home k' y (Race.Dates.date (p.quick J) C (p.t₁ x) i (a+1)) ∧ |y-z| ≤ 96032*2^k') ∨
        (ladder (p.round w hw)).tall K 96032 (armFar (p.round w hw)) z (Race.Dates.date (p.quick J) C (p.t₁ x) i a)
          (Race.Dates.date (p.quick J) C (p.t₁ x) i (a+1))) := by
  obtain ⟨z,h,d⟩ := found
  have L0 := lag0 F
  have x0 := F.x0
  have p4 := four1 p.low
  have lagq := F.lagEq
  have K2 : (2:ℝ)^K ≤ 4^p.low := by rw [←two_four]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨ρ,rfl⟩ : ∃ ρ, i = 2*ρ := by
    obtain ⟨j,_,e,_⟩ := h
    exact ⟨_,e.symm⟩
  have ρl : ρ < p.low := by omega
  change (ladder (p.round w hw)).home (2*ρ) z (p.when J C x ρ a) at h
  change |z-_| ≤ (p.job J C x ρ a).β at d
  have σ0 := F.from₁ ρ a
  have σ1 := F.till ρl (a:=a+1) ha
  have nx := F.next ρ a
  have r4 : (1:ℝ) ≤ 4^ρ := four1 ρ
  have σ2 : p.when J C x ρ a ≤ p.tJ x := by linarith
  have cap : p.clk (p.when J C x ρ a) ≤ p.stop := ((clk_mono σ2).trans (tJ_end F)).trans F.endStop
  have β := F.βle ρl ha.le
  have β0 := F.β0 ρ a
  have jump := F.jump
  obtain ⟨c,ρ',hρ,rfl,see⟩ := home_sees seed cap h
  rcases (by omega : ρ' = ρ ∨ ρ < ρ') with rfl|more
  · have xx : |(p.base x w hw:ℝ)-p.x| ≤ 42*(big (installed g).plan p.n:ℝ) := by
      have b1 := (post_near p w).1
      have b2 := base_near (x:=x) (w:=w) (hw:=hw)
      have : |p.base x w hw-p.x| ≤ 42*big (installed g).plan p.n := by rw [abs_le] at *; omega
      exact_mod_cast this
    have h2 : ((800000000000*4^p.low:ℕ):ℝ) ≤ ((installed g).lev p.n).Q := Nat.cast_le.mpr (lowBody p F)
    have h6 := mul_le_mul_of_nonneg_right h2 (body_pos (p:=p)).le
    have h3 : (big (installed g).plan p.n:ℝ) = (((installed g).lev p.n).Q:ℝ)*p.body' := by rw [big_eq]; push_cast; rfl
    have h7 : (0:ℝ) < big (installed g).plan p.n := by exact_mod_cast big_pos p
    push_cast at h6
    have h8 : ((p.job J C x ρ' a).β+120040*2^K)*p.body' ≤ (30000000000*4^p.low)*p.body' :=
      mul_le_mul_of_nonneg_right (by linarith) body_pos.le
    have h9 : ((p.job J C x ρ' a).β+24008*2^K) ≤ 800000000000*4^p.low := by linarith
    have out := (good ρ' rfl).works seed (T₁:=p.ending x) F.stop (K:=K) (by change 2*ρ' ≤ K; omega)
      (by change 8401*2^K ≤ p.when J C x ρ' a; unfold t₁ at σ0; linarith)
      (by change p.when J C x ρ' a+13602*4^ρ' ≤ p.ending x; linarith) β0
      ((le_self_add.trans F.start).trans (clk_mono (by change x ≤ p.when J C x ρ' a; unfold t₁ at σ0; linarith)))
      (by linarith)
      (fun c' hc i => dyed_stop F seed (by
        have : |c'-p.base x w hw| ≤ big (installed g).plan p.n := tiny F hc h9
        linarith [big_pos p]) i)
      ⟨c,see,(dist_iff _ _ _).mp d⟩
    change ∃ z, _ ∧ _ ∧ ((∃ k' y, _ ∧ _ ∧ (ladder (p.round w hw)).home k' y (p.when J C x ρ' (a+1)) ∧ _) ∨
      (ladder (p.round w hw)).tall K 96032 _ _ _ (p.when J C x ρ' (a+1)))
    rw [nx]
    exact out
  · refine ⟨_,h,d,?_⟩
    have big' := see.home seed cap (by unfold t₁ at σ0; linarith)
    have step : p.when J C x ρ a ≤ p.when J C x ρ (a+1) := by linarith
    by_cases fit : 2*ρ' ≤ K
    · have pw : (4:ℝ)^ρ ≤ 4^ρ' := pow_le_pow_right₀ (by norm_num) more.le
      rcases keeps (w:=w) (hw:=hw) (z₀:=(c:ℝ)/p.body') (t₀:=p.when J C x ρ a) (T:=p.when J C x ρ (a+1)) F seed K2 (by linarith)
        (by unfold t₁ at σ0; linarith) (fun y hy => inside F (by
          have := abs_sub_le y ((c:ℝ)/p.body') ((p.base x w hw:ℝ)/p.body')
          have : (4:ℝ)^ρ ≤ 4^p.low := pow_le_pow_right₀ (by norm_num) ρl.le
          linarith)) (2*ρ') fit _ _ (p.when J C x ρ (a+1)) big' (by rw [sub_self,abs_zero,sub_self]; positivity) le_rfl step
          (by rw [two_four]; linarith) le_rfl with ⟨k',y,a1,a2,a3,a4⟩|t
      · exact .inl ⟨k',y,by omega,a2,a3,a4⟩
      · exact .inr t
    · refine .inr ⟨2*ρ',_,p.when J C x ρ a,home_big F seed big',by omega,le_rfl,step,?_⟩
      rw [sub_self,abs_zero]
      have : 0 ≤ armFar (p.round w hw) (2*ρ') := by unfold armFar; positivity
      positivity

/-- §21.11. No block has a silent finish and a silent round of each scale of the climb. -/
theorem no_block (seed : Seeded) (S : p.Silent J C x w hw none)
    (one : ∀ ρ ≤ p.quick J, ∃ a < many (p.quick J) C (2*ρ), p.Silent J C x w hw (some (ρ,a))) : False := by
  have L0 := lag0 F
  have x0 := F.x0
  have p4 := four1 p.low
  have lagq := F.lagEq
  have ql := F.quickLow
  have t10 := F.t₁0
  have pos i : 0 < many (p.quick J) C i := Race.Dates.many_pos F.many' _
  -- a large home seen before the first date
  by_cases G : ∃ c, p.giant x w hw c
  · have b : p.giant x w hw (p.base x w hw) := pickOr_spec G
    obtain ⟨⟨s,κ,h1,h2,h3,h4⟩,_⟩ := b
    rw [←nat_clk (p:=p) s] at h2
    have U := beat_pos (p:=p)
    have pw : (4:ℝ)^p.low ≤ 4^κ := pow_le_pow_right₀ (by norm_num) h1
    refine seen_large F seed S h1 h2 ?_ ?_ (by rw [sub_self,abs_zero]; positivity)
    · by_cases neg : 0 ≤ p.t₁ x-6001*4^κ
      · have : p.t₁ x-6001*4^κ ≤ (s:ℝ)/p.beat := by
          rw [le_div_iff₀ U,←clk_coe neg]; exact_mod_cast h4
        linarith
      · have : 0 ≤ (s:ℝ)/p.beat := by positivity
        linarith
    · have : (s:ℝ)/p.beat ≤ p.t₁ x := by
        rw [div_le_iff₀ U,←clk_coe t10]; exact_mod_cast h3
      unfold tJ; linarith
  have b : p.small x w hw (p.base x w hw) := by
    have := (begins (w:=w) (hw:=hw) F seed).resolve_left G
    have e : p.base x w hw = pickOr (p.small x w hw) (p.post w) := by
      unfold base
      conv_lhs => unfold pickOr
      rw [dite_eq_right G]
      rfl
    rw [e]; exact pickOr_spec this
  -- one seen during the climb
  by_cases N : ∃ l : ℕ, (l:Time) ≤ p.clk (p.tJ x) ∧ p.stopped x w hw l
  · obtain ⟨l,l1,s,h1,h2,c,κ,h3,h4,h5⟩ := N
    rw [←nat_clk (p:=p) s] at h4
    have U := beat_pos (p:=p)
    refine seen_large F seed S h3 h4 ?_ ?_ h5
    · have : p.t₁ x ≤ (s:ℝ)/p.beat := by
        rw [le_div_iff₀ U,←clk_coe t10]; exact_mod_cast h1
      have : (0:ℝ) < 4^κ := by positivity
      linarith
    · rw [div_le_iff₀ U,←clk_coe (by unfold tJ; linarith)]
      have : (s:Time) ≤ p.clk (p.tJ x) := (Nat.cast_le.mpr (by omega)).trans l1
      exact_mod_cast this
  -- the climb
  obtain ⟨⟨L,Lc,lo,ok,_⟩,_⟩ := b
  have see : p.sees w hw (p.base x w hw) (rank (sizeRank (L.tag (p.clk (p.t₁ x))).width)) (p.clk (p.t₁ x)) := ⟨L,Lc,lo,ok,rfl⟩
  rcases Nat.lt_or_ge (sizeRank (L.tag (p.clk (p.t₁ x))).width) p.low with less|more
  swap
  · refine seen_large F seed S more see ?_ (by unfold tJ; linarith) (by rw [sub_self,abs_zero]; positivity)
    have : (0:ℝ) < 4^sizeRank (L.tag (p.clk (p.t₁ x))).width := by positivity
    linarith
  have tj1 : p.t₁ x ≤ p.tJ x := by unfold tJ; linarith
  have home := see.home seed (((clk_mono tj1).trans (tJ_end F)).trans F.endStop) t10
  obtain ⟨K,hK⟩ : ∃ K, K+1 = 2*p.low := ⟨2*p.low-1,by omega⟩
  have K2 : (2:ℝ)^K ≤ 4^p.low := by rw [←two_four]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have K0 : (0:ℝ) < 2^K := by positivity
  have facts : Race.Ascent.Facts (ladder (p.round w hw)) K 13602 19200 96032 384128 (p.tJ x) (armFar (p.round w hw))
      ((p.base x w hw:ℝ)/p.body') (p.t₁ x) (Race.Dates.date (p.quick J) C (p.t₁ x)) (many (p.quick J) C)
      (fun i a => ∀ ρ, i = 2*ρ → Clean w hw (p.base x w hw) (p.job J C x ρ a)) := by
    refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(Race.Dates.date_zero _).ge,fun i a _ => Race.Dates.date_succ _ _ _,
      fun i => Race.Dates.date_next _ _,fun i iK a ha => Race.Dates.date_le (by omega) ha F.small',?_,fun i iK a ha good found => ?_⟩
    · refine keeps F seed K2 (by have := F.jump; linarith) (by unfold t₁; linarith) fun y hy => inside F (hy.trans ?_)
      unfold tJ; linarith
    · exact tried F seed hK iK ha good found
  have rounds : ∀ i ≤ K, ∃ a < many (p.quick J) C i, ∀ ρ, i = 2*ρ → Clean w hw (p.base x w hw) (p.job J C x ρ a) := by
    intro i iK
    by_cases ev : ∃ ρ, i = 2*ρ
    swap
    · exact ⟨0,pos i,fun ρ e => (ev ⟨ρ,e⟩).elim⟩
    obtain ⟨ρ,rfl⟩ := ev
    have ρl : ρ < p.low := by omega
    by_cases hq : ρ ≤ p.quick J
    · obtain ⟨a,ha,Sa⟩ := one ρ hq
      refine ⟨a,ha,fun ρ' e κ y l G => ?_⟩
      obtain rfl : ρ = ρ' := by omega
      have t := job_time F ρl ha G
      have free : ¬p.stopped x w hw l := fun s => N ⟨l,(Nat.cast_le.mpr (Nat.le_add_right _ _)).trans t.2,s⟩
      exact Sa _ (show p.plan J C x w hw (some (ρ,a)) (_,y,((l:ℕ):Time)) from ⟨κ,l,rfl,hq,ha,G,free,rfl⟩)
    · refine ⟨0,pos _,fun ρ' e κ y l G => ?_⟩
      obtain rfl : ρ = ρ' := by omega
      exact S _ (show p.plan J C x w hw none (_,y,((l:ℕ):Time)) from ⟨κ,l,rfl,.middle ρ (by omega) ρl G⟩)
  obtain ⟨k,y,s,b,up,s0,s1,d⟩ := facts.climb (i₀:=2*sizeRank (L.tag (p.clk (p.t₁ x))).width) (z:=(p.base x w hw:ℝ)/p.body')
    (by rw [Race.Dates.date_zero]; exact home) (by omega) (by rw [sub_self,abs_zero]; positivity) rounds
  rw [hK] at s1
  have s1 : s ≤ p.tJ x := s1.trans (Race.Dates.date_le' F.small')
  have close : 384128*((s-p.t₁ x)+2^K)+2*96032*2^K ≤ 27000000000*4^p.low := by unfold tJ at s1; linarith
  rcases (by omega : k = 2*p.low ∨ 2*p.low < k) with rfl|more
  · obtain ⟨i,ri,dig,site,si,ei⟩ := b
    have law := laws seed (capL (w:=w) (hw:=hw) F)
    have ei : s ≤ (homes (p.round w hw)).start i+5*(1200:ℕ)*2^(2*p.low) := ei
    rw [two_four] at ei
    push_cast at ei
    have h : (ladder (p.round w hw)).home (2*p.low) y ((homes (p.round w hw)).start i) := by
      refine ⟨i,ri,dig,site,le_rfl,?_,?_⟩
      · have := law.long i ri
        have : (0:ℝ) ≤ 2^(homes (p.round w hw)).dig i := by positivity
        linarith
      · refine not_not.mpr ?_
        change i.L.sound (clockOf (p.round w hw) ((i.n:ℝ)/unit (p.round w hw)))
        rw [clockOf_nat]
        exact i.ok
    refine lands F seed S h (by linarith) (si.trans s1) ?_
    have := armFar_low (w:=w) (hw:=hw) F
    linarith
  · exact rises F seed S (r:=27000000000*4^p.low) b more (by unfold t₁ at s0; linarith) (by linarith) (by linarith) (by linarith)
end
end Spot
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Spot.begins
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Spot.tried
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Spot.no_block
