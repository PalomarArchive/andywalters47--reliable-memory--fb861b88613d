module

public import Race.Rest
public import Race.Seed
public import Race.Hold

/-! §21.11. The analysis of one block: if the finish is silent and each scale of the climb has a silent round, then a home with
almost all digits comes near the first home, which is impossible. -/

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

theorem nat_clk (n : ℕ) : p.clk ((n:ℝ)/p.beat) = n := by
  unfold clk
  rw [div_mul_cancel₀ _ beat_pos.ne']
  exact Real.toNNReal_natCast n

theorem body_pos : (0:ℝ) < p.body' := by exact_mod_cast p.body'_pos

theorem dist_iff (a b r : ℝ) : |a/p.body'-b/p.body'| ≤ r ↔ |a-b| ≤ r*p.body' := by
  rw [←sub_div,abs_div,abs_of_pos body_pos,div_le_iff₀ body_pos]

theorem two_four (κ : ℕ) : (2:ℝ)^(2*κ) = 4^κ := by rw [pow_mul]; norm_num

section
variable (F : p.Fits J C x)
include F


theorem capL : p.ending x*unit (p.round w hw) + 12288*((p.round w hw).j.s.Q:ℝ)*((p.round w hw).j.s.high:ℝ) ≤ ((p.round w hw).stop:ℝ) := by
  rw [unit_eq]; exact F.stop

/-- Small distances from the first home stay in the window. -/
theorem inside {z : ℝ} (h : |z-(p.base x w hw:ℝ)/p.body'| ≤ 800000000000*4^p.low) : central (p.round w hw) z := by
  have h1 : |z*p.body'-(p.base x w hw:ℝ)| ≤ (800000000000*4^p.low)*p.body' := by
    rw [←dist_iff,mul_div_cancel_right₀ _ body_pos.ne']; exact h
  have h2 : ((800000000000*4^p.low:ℕ):ℝ) ≤ ((installed g).lev p.n).Q := Nat.cast_le.mpr (lowBody p F)
  have h3 : (big (installed g).plan p.n:ℝ) = (((installed g).lev p.n).Q:ℝ)*p.body' := by rw [big_eq]; push_cast; rfl
  have h4 : |(p.base x w hw:ℝ)-p.x| ≤ 42*(big (installed g).plan p.n:ℝ) := by
    have b1 := (post_near p w).1
    have b2 := base_near (x:=x) (w:=w) (hw:=hw)
    have : |p.base x w hw-p.x| ≤ 42*big (installed g).plan p.n := by rw [abs_le] at *; omega
    exact_mod_cast this
  have h5 := abs_sub_le (z*p.body') (p.base x w hw:ℝ) p.x
  have h6 := mul_le_mul_of_nonneg_right h2 (body_pos (p:=p)).le
  have h7 : (0:ℝ) < big (installed g).plan p.n := by exact_mod_cast big_pos p
  push_cast at h6
  change |z*p.body'-(p.x:ℝ)| ≤ 63*(big (installed g).plan p.n:ℝ)
  rw [h3] at *
  linarith

omit F in
theorem armFar_low (_F : p.Fits J C x) : armFar (p.round w hw) (2*p.low) ≤ 22*4^p.low := by
  unfold armFar
  rw [Nat.mul_div_cancel_left _ two_pos]
  have : ((armOf (p.round w hw) (21*4^p.low):ℕ):ℝ) ≤ (21*4^p.low:ℕ) := Nat.cast_le.mpr (armOf_le _)
  have := four1 p.low
  push_cast at *
  linarith

/-- A home with more digits than those with which the finish begins. -/
theorem rises (seed : Seeded) (S : p.Silent J C x w hw none) {k : ℕ} {y s r : ℝ} (b : (ladder (p.round w hw)).big k y s) (up : 2*p.low < k)
    (s0 : x+80*p.lagU ≤ s) (s1 : s ≤ p.tJ x+13602*4^p.low) (near' : |y-(p.base x w hw:ℝ)/p.body'| ≤ r+armFar (p.round w hw) k)
    (hr : r ≤ 450000000000*4^p.low) : False := by
  obtain ⟨i,_,dig,rfl,si,ei⟩ := b
  have dig : 2*sizeRank i.size = k := dig
  set κ := sizeRank i.size with hκ
  have low : p.low < κ := by omega
  have top : κ ≤ p.top := sizeRank_mono (tag_width_le (L:=i.L) i.n)
  have L0 := lag0 F
  have pT := pow_top F top
  have x0 := F.x0
  have U := beat_pos (p:=p)
  have si : (i.n:ℝ)/p.beat ≤ s := by rw [←unit_eq (hw:=hw)]; exact si
  have ei : s ≤ (i.n:ℝ)/p.beat+5*(1200:ℕ)*2^k := by rw [←unit_eq (hw:=hw)]; exact ei
  rw [←dig,two_four] at ei
  push_cast at ei
  have F₁ := lull F seed S
  have m1 := mile_low F low
  have tJE := F.tJEnd
  have m2 : p.mile x (p.low+1) ≤ p.mile x κ := mile_mono F low
  have st := F₁.from' (t:=p.clk (p.mile x κ)) seed i low ?_ ?_ ?_ (clk_mono (mile_mono F (Nat.le_succ κ)))
  · exact finish F seed S low top st
  · have h1 : |(i.L.c:ℝ)-p.base x w hw| ≤ (r+armFar (p.round w hw) k)*p.body' := (dist_iff _ _ _).mp near'
    have h2 := farOf_start (e:=p.round w hw) (D:=p.wide) κ
    have h3 : r+armFar (p.round w hw) k ≤ (farOf (p.round w hw) p.wide κ:ℝ) := by
      have h4 : ((p.wide+armOf (p.round w hw) (21*4^κ)+6:ℕ):ℝ) ≤ farOf (p.round w hw) p.wide κ := Nat.cast_le.mpr h2
      have h5 : armFar (p.round w hw) k = (armOf (p.round w hw) (21*4^κ):ℝ)+1 := by
        unfold armFar; rw [←dig,Nat.mul_div_cancel_left _ two_pos]
      unfold wide at h4 ⊢
      push_cast at h4
      have := four1 p.low
      rw [h5]; linarith
    have := h1.trans (mul_le_mul_of_nonneg_right h3 body_pos.le)
    change |i.L.c-p.base x w hw| ≤ (farOf (p.round w hw) p.wide κ:ℤ)*(p.body':ℤ)
    exact_mod_cast this
  · have := lag_le (p:=p) (w:=w) (hw:=hw) (t:=x+p.lagU) (by linarith) (24*3) (d:=72*p.lagU) (by push_cast; linarith)
    have e : topOf (p.round w hw)-(p.low+1)+1 = 24 := by
      change p.top-(p.low+1)+1 = 24
      have := F.lowEq; omega
    rw [e]
    refine le_trans (le_of_eq ?_) (this.trans ?_)
    · push_cast; ring
    · rw [←nat_clk (p:=p) i.n]
      exact clk_mono (by linarith)
  · rw [←nat_clk (p:=p) i.n]
    exact clk_mono (by linarith)

/-- A home of the ladder, as one whose stage began not long ago. -/
theorem home_big (seed : Seeded) {k : ℕ} {y s : ℝ} (h : (ladder (p.round w hw)).home k y s) : (ladder (p.round w hw)).big k y s := by
  obtain ⟨i,ri,rfl,rfl,si,ei,_⟩ := h
  have := (laws seed (capL (w:=w) (hw:=hw) F)).short i ri
  refine ⟨i,ri,rfl,rfl,si,?_⟩
  have : (0:ℝ) ≤ (1200:ℕ)*2^(homes (p.round w hw)).dig i := by positivity
  linarith

/-- The finish answers the bridge. -/
theorem bridge_clean (S : p.Silent J C x w hw none) : Clean w hw (p.base x w hw) (p.bridge x) := by
  intro κ y l G
  have size : κ = p.low ∨ κ+1 = p.low := G.size
  rcases size with e|e
  · have t := bridge_time F G
    have near' := tiny F (bridge_far F G) (by have := four1 p.low; linarith)
    have bn := base_near (x:=x) (w:=w) (hw:=hw)
    have bp := big_pos p
    have h : p.large x w hw κ y l := ⟨G.call,e.ge,(x_tJ F).trans t.1,t.2,by rw [abs_le] at *; omega⟩
    have eq : p.cheer x w hw κ y l ↔ p.loud w hw (p.base x w hw) (p.bridge x) κ y l := by
      refine ⟨fun c => ?_,fun c => .inl ⟨e,c,G.hi⟩⟩
      rcases c with ⟨_,c,_⟩|⟨c,_⟩
      · exact c
      · omega
    rw [←decide_eq_decide.mpr eq]
    exact S _ (show p.plan J C x w hw none (_,y,((l:ℕ):Time)) from ⟨κ,l,rfl,.large h⟩)
  · have : ¬p.loud w hw (p.base x w hw) (p.bridge x) κ y l := fun c => by
      have : κ = p.low := c.1
      omega
    rw [decide_eq_false this]
    exact S _ (show p.plan J C x w hw none (_,y,((l:ℕ):Time)) from ⟨κ,l,rfl,.bridge e G⟩)

/-- A home with as many digits as those with which the finish begins. -/
theorem lands (seed : Seeded) (S : p.Silent J C x w hw none) {z t : ℝ} (h : (ladder (p.round w hw)).home (2*p.low) z t)
    (t0 : p.t₁ x-6002*4^p.low ≤ t) (t1 : t ≤ p.tJ x) (near' : |z-(p.base x w hw:ℝ)/p.body'| ≤ 150000000000*4^p.low) : False := by
  have p4 := four1 p.low
  have L0 := lag0 F
  have lag := F.lagEq
  have x0 := F.x0
  have e4 := two_four p.low
  have jump := F.jump
  have law := laws seed (capL (w:=w) (hw:=hw) F)
  have capJ : p.clk (p.tJ x) ≤ p.stop := (tJ_end F).trans F.endStop
  have early : x+80*p.lagU ≤ t := by unfold t₁ at t0; linarith
  have sp : ((Race.Follow.spread 1200:ℕ):ℝ) = 24008 := by norm_num [Race.Follow.spread]
  rcases Race.Link.keep law (f:=armFar (p.round w hw)) (fun j _ => armFar_run j) 23 le_rfl h
    (by rw [e4]; push_cast; linarith)
    (fun y hy => inside F (by
      have := abs_sub_le y z ((p.base x w hw:ℝ)/p.body')
      rw [sp,e4] at hy; push_cast at hy; linarith)) t1
    (by rw [e4]; push_cast; unfold tJ t₁ at *; linarith) (by linarith) with ⟨k',y,a1,a2,now,d⟩|⟨k,y,s,b,up,s0,s1,d⟩
  · obtain rfl : k' = 2*p.low := le_antisymm a2 a1
    rw [sp,e4] at d; push_cast at d
    have dy : |y-(p.base x w hw:ℝ)/p.body'| ≤ 160000000000*4^p.low := by
      have := abs_sub_le y z ((p.base x w hw:ℝ)/p.body')
      linarith
    obtain ⟨c,ρ,hρ,rfl,see⟩ := home_sees seed capJ now
    rcases (by omega : p.low < ρ ∨ ρ = p.low) with more|rfl
    · have := home_big F seed (see.home seed capJ (by linarith))
      refine rises F seed S (r:=160000000000*4^p.low) this (by omega) (by linarith) (by linarith) (dy.trans ?_) (by linarith)
      have : 0 ≤ armFar (p.round w hw) (2*ρ) := by unfold armFar; positivity
      linarith
    -- the attempt
    have found : ∃ c, p.sees w hw c (rank (p.bridge x).ρ) (p.clk (p.bridge x).t) ∧ |(c:ℝ)-p.base x w hw| ≤ (p.bridge x).β*p.body' := by
      refine ⟨c,see,((dist_iff _ _ _).mp dy).trans (mul_le_mul_of_nonneg_right ?_ body_pos.le)⟩
      change _ ≤ 2*(p.Rad:ℝ)
      unfold Rad; push_cast; linarith
    have βe : (p.bridge x).β = 200000000000*4^p.low := by
      change 2*(p.Rad:ℝ) = _
      unfold Rad; push_cast; ring
    have F₁ := lull F seed S
    have xx : |(p.base x w hw:ℝ)-p.x| ≤ 42*(big (installed g).plan p.n:ℝ) := by
      have b1 := (post_near p w).1
      have b2 := base_near (x:=x) (w:=w) (hw:=hw)
      have : |p.base x w hw-p.x| ≤ 42*big (installed g).plan p.n := by rw [abs_le] at *; omega
      exact_mod_cast this
    have h2 : ((800000000000*4^p.low:ℕ):ℝ) ≤ ((installed g).lev p.n).Q := Nat.cast_le.mpr (lowBody p F)
    have h6 := mul_le_mul_of_nonneg_right h2 (body_pos (p:=p)).le
    have h3 : (big (installed g).plan p.n:ℝ) = (((installed g).lev p.n).Q:ℝ)*p.body' := by rw [big_eq]; push_cast; rfl
    have h7 : (0:ℝ) < big (installed g).plan p.n := by exact_mod_cast big_pos p
    push_cast at h6
    have bpos : (0:ℝ) ≤ 4^p.low*p.body' := by positivity
    obtain ⟨z',hz,nz,out⟩ := (bridge_clean F S).works seed (T₁:=p.ending x) F.stop (K:=2*p.low) le_rfl (by rw [e4]; change _ ≤ p.tJ x; linarith)
      jump (by rw [βe]; positivity) ((clk_mono (by change x ≤ p.tJ x; linarith)).trans' (le_self_add.trans F.start))
      (by
        rw [βe,e4]
        have h8 : (200000000000*4^p.low+120040*4^p.low)*(p.body':ℝ) ≤ (800000000000*4^p.low)*p.body' :=
          mul_le_mul_of_nonneg_right (by linarith) body_pos.le
        rw [←h3] at h6
        linarith)
      (fun c' hc i => by
        have near₂ : |c'-p.base x w hw| ≤ 17*big (installed g).plan p.n := by
          have : |c'-p.base x w hw| ≤ big (installed g).plan p.n := tiny F (hc.trans_eq (by rw [βe,e4])) (by linarith)
          linarith [big_pos p]
        exact dyed_stop F seed near₂ i)
      found
    rw [βe] at nz
    rcases out with ⟨k',_,b1,b2,_⟩|⟨k,y,s,b,up,s0,s1,d⟩
    · have : (p.bridge x).ρ = p.low := rfl
      omega
    · rw [e4] at d
      refine rises F seed S (r:=250000000000*4^p.low) b up (by change p.tJ x ≤ s at s0; linarith) s1 ?_ (by linarith)
      have := abs_sub_le y z' ((p.base x w hw:ℝ)/p.body')
      linarith
  · rw [sp,e4] at d; push_cast at d
    refine rises F seed S (r:=160000000000*4^p.low) b up (by linarith) (by linarith) ?_ (by linarith)
    have := abs_sub_le y z ((p.base x w hw:ℝ)/p.body')
    linarith
end
end Spot
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Spot.lands
