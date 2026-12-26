module

public import Race.Season
public import Race.Front

/-! §21.11. The arm which the center has chosen grows as long as the next place is open. -/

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
variable {g : Goal} {e : Round g} {c : ℤ} {i k l m : Address e.j.s} {r D : Bool} {a b s t u T : Time} {L : Life e} {S v w : ℕ}

theorem faceOutward {s : Level} {x : Sprout s}
    (oriented : further r (center s) x.addr.val) (dir : x.dir = r) :
    r = outwardAttempt x := by
  rw [outwardAttempt]
  split
  · exact dir.symm
  rename_i off
  unfold Fourteen.attempt
  cases r
  · exact (decide_eq_false (not_lt.mpr oriented)).symm
  exact (decide_eq_true (lt_of_le_of_ne oriented (Ne.symm off))).symm

/-- A walk of n steps of which at most N fail. -/
theorem walk (P : ℕ → ℕ → Prop) (bad : ℕ → Prop) {n N M o : ℕ} (stay : ∀ m j, j < n → P m j → P m (j+1))
    (go : ∀ m j, j < n → m < M → ¬bad j → P m j → P (m+1) (j+1)) (first : P o 0)
    (few : ((Finset.range n).filter bad).card ≤ N) (room : M + N ≤ o + n) : ∃ m, M ≤ m ∧ P m n := by
  have main : ∀ j ≤ n, ∃ m, P m j ∧ (M ≤ m ∨ o + j ≤ m + ((Finset.range j).filter bad).card) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨o,first,.inr (by simp)⟩
    | succ j ih =>
      intro le
      obtain ⟨m,p,h⟩ := ih (by omega)
      have more : ((Finset.range j).filter bad).card ≤ ((Finset.range (j+1)).filter bad).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (Nat.le_succ j)))
      by_cases far : M ≤ m
      · exact ⟨m,stay m j (by omega) p,.inl far⟩
      have h := h.resolve_left far
      by_cases b : bad j
      · refine ⟨m,stay m j (by omega) p,.inr ?_⟩
        rw [Finset.range_add_one,Finset.filter_insert,ite_eq_left b,Finset.card_insert_of_notMem (by simp)]
        omega
      · exact ⟨m+1,go m j (by omega) (by omega) b p,.inr (by omega)⟩
  obtain ⟨m,p,h⟩ := main n le_rfl
  exact ⟨m,h.elim id fun h => by omega,p⟩

theorem bornDir (step : Follows (atCol e.j c i.val u) (col e.j c i.val t)) (on : here e c i t)
    (was : (col e.j c i.val u).kind = .latent) : (col e.j c i.val t).dir = decide (center e.j.s ≤ i.val) := by
  have no : ¬Control.continuing (atCol e.j c i.val u) (change (atCol e.j c i.val u)) := fun g => g.1.2 was
  have live : (col e.j c i.val t).kind.live := by
    rw [show (col e.j c i.val t).kind = .germ from on.1]; decide
  obtain ⟨x,eq⟩ := step.on live.1
  have germ : (change (atCol e.j c i.val u)).kind = .germ := step.kind.symm.trans on.1
  have addr : (change (atCol e.j c i.val u)).core.val.addr.val = i.val := by
    refine Eq.trans ?_ on.2
    change _ = (col e.j c i.val t).core.val.addr.val
    rw [eq,put_core]
    change _ = (writeCore (atCol e.j c i.val u) (change (atCol e.j c i.val u)).core).val.addr.val
    have nm : (atCol e.j c i.val u).center.2.kind ≠ .member := fun h => Kind.noConfusion (h.symm.trans was)
    have nl : ¬(atCol e.j c i.val u).center.2.kind.live := fun g => g.2 was
    simp [writeCore,nm,nl]
  have same (d : D e.j.s) : (put d x).dir = d.dir := by unfold put; split <;> rfl
  rw [eq,same]
  change (if Control.continuing (atCol e.j c i.val u) (change (atCol e.j c i.val u)) then
      dirStep (atCol e.j c i.val u) else if (change (atCol e.j c i.val u)).kind = .germ then
        decide (center e.j.s ≤ (change (atCol e.j c i.val u)).core.val.addr.val) else true) = _
  rw [ite_eq_right no,ite_eq_left germ,addr]

/-- In the step number j from p on, the places beside the end of the arm D are open. -/
def Life.free (L : Life e) (D : Bool) (w : ℕ) (p : Time) (j : ℕ) : Prop :=
  ∀ s ∈ Set.Icc (p+(j:Time)*((2+stride:ℕ)*e.j.s.high)) (p+(j+1:ℕ)*((2+stride:ℕ)*e.j.s.high)),
    ∀ i : Address e.j.s, onArm D i → stands L.round L.c i s →
      (∀ l : Address e.j.s, onArm D l → dist e.j l = dist e.j i + 1 → ¬stands L.round L.c l s) → ∀ y, Seventeen.site (pitch e (body e.j L.c i.val) (!D)) e.j.s.B D y →
      e.j.present y s → Loose e y (body e.j L.c i.val) (!D) w s

/-- Where a cell has its direction from. -/
theorem Life.dirCall (seed : Seeded) (cap : u ≤ e.stop) (ok : L.sound u) (was : stands L.round L.c i u) (now : stands L.round L.c i t)
    (step : Follows (atCol e.j L.c i.val u) (col e.j L.c i.val t)) :
    (col e.j L.c i.val t).dir = (col e.j L.c i.val u).dir ∨
    (i = L.m ∧ ¬gGrowing (col e.j L.c L.m.val u).sprout.toCell ∧ (col e.j L.c i.val t).dir = Life.choice (col e.j L.c L.m.val u).ends) ∨
    ∃ k : Address e.j.s, stands L.round L.c k u ∧ (col e.j L.c i.val t).dir = (col e.j L.c k.val u).dir := by
  rw [updateDir step was.1 now.1,dirStep]
  by_cases grow : gGrowing (col e.j L.c i.val u).sprout.toCell
  · exact .inl (ite_eq_right fun h => h.2 grow)
  right
  rw [ite_eq_left ⟨was.1,grow⟩]
  have label : (col e.j L.c i.val u).core.val.addr.val = i.val := was.2.1
  by_cases mid : i.val = center e.j.s
  · have : i = L.m := Subtype.ext (mid.trans L.born.mid.symm)
    subst this
    exact .inl ⟨rfl,grow,ite_eq_left (label.trans mid)⟩
  right
  obtain ⟨r,arm⟩ := someArm i
  have pos : 0 < dist e.j i := by unfold dist; omega
  obtain ⟨k,hk⟩ : ∃ k : Address e.j.s, i.val = k.val + sign r := by
    refine ⟨⟨i.val-sign r,?_⟩,by ring⟩
    have a := i.property
    have b := L.m.property
    have c := L.born.mid
    unfold onArm at arm
    rw [Set.mem_Ico] at a b ⊢
    cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at arm ⊢ <;> omega
  have armK : onArm r k := by
    unfold onArm at arm ⊢
    cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at arm hk ⊢ <;> omega
  have far := (next_arm hk armK).2
  have way : decide ((col e.j L.c i.val u).core.val.addr.val < center e.j.s) = !r := by
    rw [label]
    unfold onArm at arm
    cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true] at arm <;> simp <;> omega
  have stK := filled (e:=L.round) (k:=k) seed cap ok was arm armK (by change dist e.j k ≤ dist e.j i; omega)
  have side := (seesNext (l:=k) (r:=!r) (L.home i).inside cap ⟨was.1,was.2.1⟩ ⟨stK.1,stK.2.1⟩
    (by cases r <;> simp [sign] at hk ⊢ <;> omega) (oneHue (e:=L.round) seed cap ok was armK hk).symm).2
  refine ⟨k,stK,(ite_eq_right fun h => mid (label.symm.trans h)).trans ?_⟩
  change ((atCol e.j L.c i.val u).side (decide ((col e.j L.c i.val u).core.val.addr.val < center e.j.s))).2.dir = _
  rw [way,side]

namespace Season
variable (F : Season L S v w a b) (seed : Seeded)
include F seed

/-- The last cell of each arm before the growing time, and the extents of the center from soon after on. -/
theorem tips (r : Bool) (as : a + 3*e.j.s.high ≤ s) (st : s + (2*w:ℕ)*e.j.s.high ≤ t) (tb : t ≤ b)
    (early : 20*L.age t < 20*S + 3*(e.j.s.plan.R*w)) :
    ∃ k : Address e.j.s, onArm r k ∧ stands L.round L.c k s ∧
      ∀ u, t ≤ u → u ≤ b → 20*L.age u < 20*S + 3*(e.j.s.plan.R*w) → limitAt e L.c L.m u r = k.val ∧
        ∀ l : Address e.j.s, onArm r l → dist e.j l = dist e.j k + 1 → ¬stands L.round L.c l u := by
  have st' := le_self_add.trans st
  have as' := le_self_add.trans as
  have cap := tb.trans F.cap
  have ok := F.ok.earlier tb
  have core := L.core seed (F.lo.trans (as'.trans st')) cap ok
  have armM : onArm r L.m := by have := L.born.mid; unfold onArm; cases r <;> simp <;> omega
  obtain ⟨k,stk,eq⟩ : ∃ k : Address e.j.s, stands L.round L.c k t ∧ k.val = limitAt e L.c L.m t r :=
    endpointAt (e:=L.round) seed cap ok core r
  have arm : onArm r k := by
    have good := strictStage seed g e _ (L.home.roomy L.m) t cap core.1
    have low := good.2.2.2.1
    have high := good.2.2.2.2
    have label : (col e.j L.c L.m.val t).core.val.addr.val = L.m.val := core.2.1
    change (col e.j L.c L.m.val t).core.val.addr.val ≤ ((col e.j L.c L.m.val t).ends true).val at high
    change ((col e.j L.c L.m.val t).ends false).val ≤ (col e.j L.c L.m.val t).core.val.addr.val at low
    have mid := L.born.mid
    rw [label] at low high
    have eq : k.val = ((col e.j L.c L.m.val t).ends r).val := eq
    unfold onArm
    cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  have old := F.quiet seed as st' tb stk early
  have wide := (F.cell seed ⟨as'.trans st',tb⟩ stk).1
  have last (u : Time) (tu : t ≤ u) (ub : u ≤ b) (early' : 20*L.age u < 20*S + 3*(e.j.s.plan.R*w)) (l : Address e.j.s)
      (armL : onArm r l) (far : dist e.j l = dist e.j k + 1) : ¬stands L.round L.c l u := by
    intro stl
    have wl := (F.cell seed ⟨as'.trans (st'.trans tu),ub⟩ stl).1
    have was := F.quiet seed as (st'.trans tu) ub stl early'
    have reach := L.spread (d:=dist e.j l) seed cap ok was armL armM (by rw [L.zero,Nat.zero_add])
      ((add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 2 wl) zero_le) _).trans st)
    rw [←eq] at reach
    unfold further at reach
    unfold onArm at arm armL
    unfold dist at far
    cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true] at arm armL reach <;> omega
  refine ⟨k,arm,old,fun u tu ub early' => ⟨?_,last u tu ub early'⟩⟩
  exact L.outermost (d:=dist e.j k) seed (ub.trans F.cap) (F.ok.earlier ub) old arm armM (by rw [L.zero,Nat.zero_add])
    ((add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 2 wide) zero_le) _).trans (st.trans tu))
    (last u tu ub early')

/-- §16.3. All cells have the direction which the center chose from the two extents before the growing time. -/
theorem heads (room : a + (4*w+9:ℕ)*e.j.s.high ≤ b) (calm : L.age (a + (4*w+9:ℕ)*e.j.s.high) + 1 < S + e.j.s.plan.R*v/10) :
    ∃ k : Bool → Address e.j.s, ∃ D : Bool,
      (∀ r, onArm r (k r) ∧ stands L.round L.c (k r) (a+3*e.j.s.high) ∧ ∀ u, a + (4*w+9:ℕ)*e.j.s.high ≤ u → u ≤ b →
        20*L.age u < 20*S + 3*(e.j.s.plan.R*w) → ∀ l : Address e.j.s, onArm r l → dist e.j l = dist e.j (k r) + 1 → ¬stands L.round L.c l u) ∧
      (D = decide ((k false).val = germEnd e.j.s false ∨
        ((k true).val ≠ germEnd e.j.s true ∧ |(k true).val - center e.j.s| ≤ |(k false).val - center e.j.s|))) ∧
      ∀ t, a + (4*w+9:ℕ)*e.j.s.high ≤ t → t ≤ b → ∀ i : Address e.j.s, stands L.round L.c i t → (col e.j L.c i.val t).dir = D := by
  have vw : v ≤ w := by
    have p := F.phase a ⟨le_rfl,F.ab⟩
    exact p.lo.trans (F.narrow a ⟨le_rfl,F.ab⟩)
  have wide : e.j.s.plan.R*v ≤ e.j.s.plan.R*w := Nat.mul_le_mul_left _ vw
  set a₀ := a+3*e.j.s.high with h0
  set a₁ := a₀ + (2*w:ℕ)*e.j.s.high with h1
  set a₂ := a₁ + (2*(w+1):ℕ)*e.j.s.high with h2
  set a₃ := a + (4*w+9:ℕ)*e.j.s.high with h3
  have eq3 : a₃ = a₂ + 4*e.j.s.high := by rw [h3,h2,h1,h0]; push_cast; ring
  have a01 : a₀ ≤ a₁ := le_self_add
  have a12 : a₁ ≤ a₂ := le_self_add
  have a23 : a₂ ≤ a₃ := by rw [eq3]; exact le_self_add
  have aa0 : a ≤ a₀ := le_self_add
  have early (u : Time) (h : a ≤ u) (u3 : u ≤ a₃) : L.age u + 1 < S + e.j.s.plan.R*v/10 := by
    have := F.ages seed h u3 room; omega
  have early' (u : Time) (h : a ≤ u) (u3 : u ≤ a₃) : 20*L.age u < 20*S + 3*(e.j.s.plan.R*w) := by
    have := early u h u3; omega
  choose k arm old far using fun r => F.tips seed r (s:=a₀) (t:=a₁) le_rfl le_rfl ((a12.trans a23).trans room)
    (early' _ (aa0.trans a01) (a12.trans a23))
  have a13 := a12.trans a23
  refine ⟨k,_,fun r => ⟨arm r,old r,fun u h ub e' => (far r u (a13.trans h) ub e').2⟩,rfl,?_⟩
  set D := decide ((k false).val = germEnd e.j.s false ∨
        ((k true).val ≠ germEnd e.j.s true ∧ |(k true).val - center e.j.s| ≤ |(k false).val - center e.j.s|)) with hD
  have base : ∀ s ∈ Set.Icc a₁ b, stands L.round L.c L.m s → ¬gGrowing (col e.j L.c L.m.val s).sprout.toCell →
      Life.choice (col e.j L.c L.m.val s).ends = D := by
    intro s hs st no
    have day : s ∈ Set.Icc a b := ⟨(aa0.trans a01).trans hs.1,hs.2⟩
    obtain ⟨_,_,_,h1,h2,h3,h4,_⟩ := F.cell seed day st
    have p := F.phase s day
    have before := p.before
    have span := p.span
    rw [F.start s day] at span
    have low : (face e L.c L.m s).age < S + e.j.s.plan.R*(face e L.c L.m s).size/10 := by
      by_contra! big
      refine no ⟨?_,?_⟩
      · change (face e L.c L.m s).start + e.j.s.plan.R*(face e L.c L.m s).size/10 ≤ (face e L.c L.m s).age
        rwa [h1]
      · change (face e L.c L.m s).age < (face e L.c L.m s).stop
        rw [h2]
        change L.age s < _
        omega
    have small : (face e L.c L.m s).size ≤ w := by
      rcases Nat.lt_or_ge ((face e L.c L.m s).age + 1) (S + e.j.s.plan.R*v/10) with g|g
      · rw [h3 g]; exact vw
      · rw [h4 g]
    have small := Nat.mul_le_mul_left e.j.s.plan.R small
    have e' : 20*L.age s < 20*S + 3*(e.j.s.plan.R*w) := by
      change 20*(face e L.c L.m s).age < _
      omega
    have x := (far false s hs.1 hs.2 e').1
    have y := (far true s hs.1 hs.2 e').1
    unfold limitAt at x y
    unfold Life.choice spanTo
    rw [x,y]
  have dirs (i : Address e.j.s) (st : stands L.round L.c i a₁) (t : Time) (lo : a₂ ≤ t) (hi : t ≤ b) : (col e.j L.c i.val t).dir = D := by
    have near' := (F.cell seed ⟨aa0.trans a01,(a13).trans room⟩ st).1
    refine L.dirs seed F.cap F.ok base (fun i st s hs sb grow => ?_) st
      (le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2*(dist e.j i+1) ≤ 2*(w+1))) zero_le) _) lo) hi
    have near' := (F.cell seed ⟨aa0.trans a01,(a13).trans room⟩ st).1
    have s2 : s ≤ a₂ := hs.2.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by
      exact_mod_cast (by omega : 2*(dist e.j i+1) ≤ 2*(w+1))) zero_le) _)
    have day : s ∈ Set.Icc a b := ⟨(aa0.trans a01).trans hs.1,sb⟩
    have e' := early s day.1 (s2.trans a23)
    obtain ⟨_,h0,_,h1,_,h3,_⟩ := F.cell seed day (F.ok.stay (e:=L.round) seed F.cap st hs.1 sb)
    have grow := grow.1
    change (face e L.c i s).start + e.j.s.plan.R*(face e L.c i s).size/10 ≤ (face e L.c i s).age at grow
    rw [h1,h3 (by omega)] at grow
    omega
  have first (i : Address e.j.s) (t : Time) (lo : a₂ ≤ t) (hi : t ≤ a₃) (st : stands L.round L.c i t) : (col e.j L.c i.val t).dir = D := by
    refine dirs i (F.quiet seed a01 (a12.trans lo) (hi.trans room) st
      (early' t ((aa0.trans a01).trans (a12.trans lo)) hi)) t lo (hi.trans room)
  suffices ∀ n : ℕ, ∀ t : Time, ⌊t⌋₊ = n → a₂ ≤ t → t ≤ b → ∀ i : Address e.j.s, stands L.round L.c i t →
      (col e.j L.c i.val t).dir = D from fun t lo hi i st => this _ t rfl (a23.trans lo) hi i st
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t date lo hi i st
    rcases le_total t a₃ with t3|t3
    · exact first i t lo t3 st
    have capT := hi.trans F.cap
    obtain ⟨u,v',older,lag,vt,up,_,_,step,soon⟩ := lastCall (seed g e.j) (L.home i).inside capT st.1
    have near' : t ≤ u + 2*e.j.s.high := by
      refine (soon.trans (add_le_add_left up.le _)).trans_eq ?_
      ring
    have less : ⌊u⌋₊ < ⌊t⌋₊ := older.trans_le (Nat.floor_mono vt)
    have ut : u < t := by
      by_contra! no
      exact absurd (Nat.floor_mono no) (not_le.mpr less)
    have H : 0 < e.j.s.high := zero_lt_one.trans_le (high_one e)
    have u2 : a₂ + 2*e.j.s.high ≤ u := by
      refine le_of_add_le_add_right (a:=2*e.j.s.high) (le_trans (le_of_eq ?_) (t3.trans near'))
      rw [eq3]; ring
    have au2 := le_self_add.trans u2
    have aa2 : a ≤ a₂ := (aa0.trans a01).trans a12
    have ub := ut.le.trans hi
    have day : u ∈ Set.Icc a b := ⟨aa2.trans au2,ub⟩
    have near := (F.cell seed ⟨(aa2.trans a23).trans t3,hi⟩ st).1
    have lt := less.trans_eq date
    change Follows (atCol e.j L.c i.val u) (col e.j L.c i.val t) at step
    by_cases was : (col e.j L.c i.val u).kind = .germ
    · obtain ⟨addr,_,_⟩ := captured step was st.1
      have was' := F.stand seed day ⟨was,(congrArg Subtype.val addr).symm.trans st.2.1⟩ near
      rcases L.dirCall seed (ub.trans F.cap) (F.ok.earlier ub) was' st step with h|⟨rfl,no,h⟩|⟨k,stk,h⟩
      · exact h.trans (ih _ lt u rfl au2 ub i was')
      · exact h.trans (base u ⟨a12.trans au2,ub⟩ was' no)
      · exact h.trans (ih _ lt u rfl au2 ub k stk)
    have lat : (col e.j L.c i.val u).kind = .latent := by
      by_contra lat
      by_cases vac : (col e.j L.c i.val u).kind = .vac
      · exact step.vacant vac (by rw [show (col e.j L.c i.val t).kind = .germ from st.1]; decide)
      · exact was (noMembers seed g e _ (L.home.roomy i) u (ub.trans F.cap) ⟨vac,lat⟩)
    rw [bornDir step ⟨st.1,st.2.1⟩ lat]
    rcases madeFull seed L.home.roomy capT ⟨st.1,st.2.1⟩ ut.le step was with ⟨mid,_⟩|⟨k,r,inw,there,wish,_⟩
    · have same : i = L.m := Subtype.ext (mid.trans L.born.mid.symm)
      subst same
      exact (was (L.core seed (F.lo.trans day.1) (ub.trans F.cap) (F.ok.earlier ub)).1).elim
    obtain ⟨q,q',older,lag,qu,up,_,_,read,soon⟩ := lastCall (seed g e.j) (L.home k).inside (ub.trans F.cap) there.1
    have qu' : u ≤ q + 2*e.j.s.high := by
      refine (soon.trans (add_le_add_left up.le _)).trans_eq ?_
      ring
    have less' : ⌊q⌋₊ < ⌊u⌋₊ := older.trans_le (Nat.floor_mono qu)
    have qlt : q < u := by
      by_contra! no
      exact absurd (Nat.floor_mono no) (not_le.mpr less')
    have aq : a₂ ≤ q := le_of_add_le_add_right (u2.trans qu')
    have want := read.germWants there.1 (!r) wish
    have onQ : (col e.j L.c k.val q).kind = .germ := want.1
    obtain ⟨addr,_,_⟩ := captured read onQ there.1
    have dayQ : q ∈ Set.Icc a b := ⟨aa2.trans aq,qlt.le.trans ub⟩
    have stk := F.stand seed dayQ ⟨onQ,(congrArg Subtype.val addr).symm.trans there.2⟩ (by have := inw.2; omega)
    have dirK := ih _ (less'.trans lt) q rfl aq dayQ.2 k stk
    have way : (!r) = (col e.j L.c k.val q).dir := want.2.2.2.2.2.2.1
    rw [←dirK,←way]
    obtain ⟨pos,far⟩ := inw
    unfold dist at far
    cases r <;> simp [sign] at pos ⊢ <;> omega

/-- The last cell of the chosen arm bids during the growing time, if nobody strikes it. -/
theorem posts {p q : Time} (head : ∀ i : Address e.j.s, ∀ s ∈ Set.Icc p q, stands L.round L.c i s → (col e.j L.c i.val s).dir = D)
    (ap : a ≤ p) (pt : p + 2*e.j.s.high ≤ t) (tq : t ≤ q) (qb : q ≤ b) (arm : onArm D k) (small : dist e.j k < w) (st : stands L.round L.c k p)
    (alone : ∀ s ∈ Set.Icc p q, ∀ l : Address e.j.s, onArm D l → dist e.j l = dist e.j k + 1 → ¬stands L.round L.c l s)
    (inside : germEnd e.j.s false < k.val ∧ k.val < germEnd e.j.s true)
    (begin' : 20*S + 3*(e.j.s.plan.R*w) + 20*w ≤ 20*L.age p) (finish : 10*L.age q + (e.j.s.plan.R+230)*w < 10*(S+e.j.s.plan.R*v))
    (safe : ∀ s ∈ Set.Icc p q, ¬rival (atCol e.j L.c k.val s)) : Posts (col e.j L.c k.val t) (!D) w := by
  have vw : v ≤ w := by
    have p := F.phase a ⟨le_rfl,F.ab⟩
    exact p.lo.trans (F.narrow a ⟨le_rfl,F.ab⟩)
  have wide : e.j.s.plan.R*v ≤ e.j.s.plan.R*w := Nat.mul_le_mul_left _ vw
  have low := le_self_add.trans pt
  have record (i : Address e.j.s) (s : Time) (hs : s ∈ Set.Icc p q) (st : stands L.round L.c i s) (near' : dist e.j i ≤ w) :
      (face e L.c i s).size = w ∧ (face e L.c i s).start = S ∧ (face e L.c i s).stop = S + e.j.s.plan.R*v ∧
        20*S + 3*(e.j.s.plan.R*w) ≤ 20*(face e L.c i s).age ∧ 10*(face e L.c i s).age + (e.j.s.plan.R+230)*w < 10*(S+e.j.s.plan.R*v) ∧
        (face e L.c i s).bit = true := by
    have day : s ∈ Set.Icc a b := ⟨ap.trans hs.1,hs.2.trans qb⟩
    obtain ⟨_,h1,h2,h3,h4,_,h6,h7⟩ := F.cell seed day st
    have x := F.ages seed ap hs.1 day.2
    have y := F.ages seed day.1 hs.2 qb
    refine ⟨h6 (by omega),h3,h4,by omega,by omega,h7⟩
  have cells : (e.j.s.plan.R+230)*w = e.j.s.plan.R*w + 230*w := Nat.add_mul _ _ _
  have grows (i : Address e.j.s) (s : Time) (hs : s ∈ Set.Icc p q) (st : stands L.round L.c i s) (near' : dist e.j i ≤ w) :
      gGrowing (col e.j L.c i.val s).sprout.toCell := by
    obtain ⟨h1,h2,h3,h4,h5,_⟩ := record i s hs st near'
    constructor
    · change (face e L.c i s).start + e.j.s.plan.R*(face e L.c i s).size/10 ≤ (face e L.c i s).age
      rw [h1,h2]; omega
    · change (face e L.c i s).age < (face e L.c i s).stop
      rw [h3]; omega
  have now (s : Time) (hs : s ∈ Set.Icc p q) : stands L.round L.c k s := F.ok.stay (e:=L.round) seed F.cap st hs.1 (hs.2.trans qb)
  have young (s : Time) (hs : s ∈ Set.Icc p q) : (face e L.c k s).age < Gap15.stopAt e.j.s ∧ (face e L.c k s).age ≤ e.j.s.U-2*e.j.s.Q ∧
      (face e L.c k s).age ≠ e.j.s.U-1 := by
    have age := beforeCompute g e (seed g e.j) (room1024 e) _ (L.home k) s ((hs.2.trans qb).trans F.cap) (now s hs).1
    change (face e L.c k s).age < e.j.s.compute at age
    have ready := (Gap15.affordable (s:=e.j.s) (huge g)).fit
    have ages := stages e.j.s
    have two : 2*e.j.s.Q ≤ Gap15.shrinkAges*e.j.s.Q := Nat.mul_le_mul_right _ (by decide)
    refine ⟨by omega,by omega,by omega⟩
  have wants (s : Time) (hs : s ∈ Set.Icc p q) : germWants (col e.j L.c k.val s).sprout D := by
    have st := now s hs
    obtain ⟨h1,h2,h3,h4,h5,_⟩ := record k s hs st small.le
    have label : (col e.j L.c k.val s).sprout.addr.val = k.val := st.2.1
    have dir := head k s hs st
    have cap := (hs.2.trans qb).trans F.cap
    have ok := F.ok.earlier (hs.2.trans qb)
    refine ⟨st.1,grows k s hs st small.le,?_,(young s hs).1,by rw [label]; exact inside.1,by rw [label]; exact inside.2,dir.symm,
      faceOutward ?_ dir,?_,?_,?_⟩
    · change 10*(face e L.c k s).age + e.j.s.plan.R*(face e L.c k s).size < 10*(face e L.c k s).stop + _
      rw [h1,h3]; omega
    · rw [label]
      unfold onArm at arm; unfold further
      exact arm
    · change |(col e.j L.c k.val s).sprout.addr.val - center e.j.s| < ((face e L.c k s).size:ℤ)
      rw [label,h1]
      have h := Int.natCast_natAbs (k.val-center e.j.s)
      unfold dist at small
      omega
    · obtain ⟨j,stJ,eq⟩ : ∃ j : Address e.j.s, stands L.round L.c j s ∧ j.val = limitAt e L.c k s D :=
        endpointAt (e:=L.round) seed cap ok st D
      have far := L.spread (d:=0) seed cap ok st arm arm rfl (by simp)
      rw [←eq] at far
      apply Subtype.ext
      change limitAt e L.c k s D = (col e.j L.c k.val s).sprout.addr.val
      rw [label,←eq]
      by_contra no
      have armJ : onArm D j := by
        unfold further at far; unfold onArm at arm ⊢
        cases D <;> simp only [Bool.false_eq_true,ite_false,ite_true] at arm far ⊢ <;> omega
      have beyond : dist e.j k + 1 ≤ dist e.j j := by
        unfold further at far; unfold onArm at arm armJ; unfold dist
        cases D <;> simp only [Bool.false_eq_true,ite_false,ite_true] at arm armJ far <;> omega
      obtain ⟨l,pos⟩ : ∃ l : Address e.j.s, l.val = k.val + sign D := by
        refine ⟨⟨k.val+sign D,?_⟩,rfl⟩
        have a := k.property
        have b := j.property
        unfold dist at beyond
        unfold onArm at arm armJ
        rw [Set.mem_Ico] at a b ⊢
        cases D <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at arm armJ ⊢ <;> omega
      obtain ⟨armL,farL⟩ := next_arm pos arm
      exact alone s hs l armL farL (filled (e:=L.round) (k:=l) seed cap ok stJ armJ armL (by change dist e.j l ≤ dist e.j j; omega))
    · change 20*(face e L.c k s).start + 3*(e.j.s.plan.R*(face e L.c k s).size) ≤ 20*(face e L.c k s).age
      rw [h1,h2]; exact h4
  have day : t ∈ Set.Icc p q := ⟨low,tq⟩
  have cap := (tq.trans qb).trans F.cap
  have ok := F.ok.earlier (tq.trans qb)
  obtain ⟨u,pu,ut,_,_,was,on,step⟩ := L.reads seed cap ok st pt
  have dayU : u ∈ Set.Icc p q := ⟨pu,ut.le.trans tq⟩
  have okU := ok.earlier ut.le
  have capU := ut.le.trans cap
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := record k t day on small.le
  have both := sends step (wants u dayU) (by rw [show (col e.j L.c k.val t).kind = .germ from on.1]; decide)
  have calm : ¬charged (atCol e.j L.c k.val u) := by
    intro bad
    rcases orBid (e:=L.round) was okU seed capU bad with h|⟨j,r,cl,h⟩
    · exact safe u dayU h
    have stJ := cl.2.2.1
    have nearJ : dist e.j j ≤ w := (F.cell seed ⟨ap.trans pu,dayU.2.trans qb⟩ stJ).1
    obtain ⟨a1,_,_,_,_,a6⟩ := record k u dayU was small.le
    obtain ⟨b1,_,_,_,_,b6⟩ := record j u dayU stJ nearJ
    rcases h with h|⟨_,_,h|h⟩
    · exact h ((ordered (e:=L.round) seed capU okU).paired u le_rfl k j r was cl)
    · exact h (Fin.ext (a1.trans b1.symm))
    · exact h (a6.trans b6.symm)
  have clean := (calmStep step was.1 calm (fun h => (young u dayU).2.2 h)).2
  refine ⟨on.1,by rw [Bool.not_not]; exact both.1,by rw [Bool.not_not]; exact both.2,by rw [clean]; rfl,grows k t day on small.le,?_,?_,h1.ge,h6,(young t day).2.1⟩
  · have label : (col e.j L.c k.val t).sprout.addr.val = k.val := on.2.1
    rw [label]; exact inside
  · change 10*(face e L.c k t).age + (e.j.s.plan.R+230)*(face e L.c k t).size < 10*(face e L.c k t).stop
    rw [h1,h3]; exact h5

/-- One more cell. -/
theorem step {p q : Time} (head : ∀ i : Address e.j.s, ∀ s ∈ Set.Icc p q, stands L.round L.c i s → (col e.j L.c i.val s).dir = D)
    (ap : a ≤ p) (pq : p + (2+stride:ℕ)*e.j.s.high = q) (qb : q ≤ b) (arm : onArm D k) (small : dist e.j k < w) (st : stands L.round L.c k p)
    (inside : germEnd e.j.s false < k.val ∧ k.val < germEnd e.j.s true)
    (begin' : 20*S + 3*(e.j.s.plan.R*w) + 20*w ≤ 20*L.age p) (finish : 10*L.age q + (e.j.s.plan.R+230)*w < 10*(S+e.j.s.plan.R*v))
    (safe : ∀ s ∈ Set.Icc p q, ¬rival (atCol e.j L.c k.val s)) (dyed : Dyed e (body e.j L.c k.val) q)
    (loose : ∀ s ∈ Set.Icc p q, (∀ l : Address e.j.s, onArm D l → dist e.j l = dist e.j k + 1 → ¬stands L.round L.c l s) →
      ∀ y, Seventeen.site (pitch e (body e.j L.c k.val) (!D)) e.j.s.B D y → e.j.present y s →
      Loose e y (body e.j L.c k.val) (!D) w s) :
    ∃ l : Address e.j.s, onArm D l ∧ dist e.j l = dist e.j k + 1 ∧ stands L.round L.c l q := by
  by_contra no
  have eq : p + 2*e.j.s.high + (stride:Time)*e.j.s.high = q := by rw [←pq]; push_cast; ring
  have alone : ∀ s ∈ Set.Icc p q, ∀ l : Address e.j.s, onArm D l → dist e.j l = dist e.j k + 1 → ¬stands L.round L.c l s :=
    fun s hs l al far stl => no ⟨l,al,far,F.ok.stay (e:=L.round) seed F.cap stl hs.2 qb⟩
  have front : Front e (body e.j L.c k.val) (!D) w (p+2*e.j.s.high) q q := by
    refine ⟨dyed,le_rfl,le_add_self,fun t ht => ?_,fun t ht y site on => ?_⟩
    · exact F.posts seed head ap ht.1 ht.2 qb arm small st alone inside begin' finish safe
    · exact loose t ⟨le_self_add.trans ht.1,ht.2⟩ (alone t ⟨le_self_add.trans ht.1,ht.2⟩) y (by rwa [Bool.not_not] at site) on
  obtain ⟨u,t,au,ut,tq,take⟩ := front.takes seed eq.le
  obtain ⟨l,pos⟩ : ∃ l : Address e.j.s, l.val = k.val + sign D := by
    refine ⟨⟨k.val+sign D,?_⟩,rfl⟩
    have a := k.property
    have q := (stages e.j.s).1
    unfold germEnd at inside
    rw [Set.mem_Ico] at a ⊢
    cases D <;> simp [sign] at inside ⊢ <;> omega
  obtain ⟨armL,farL⟩ := next_arm pos arm
  have place : pitch e (body e.j L.c k.val) (!D) = body e.j L.c l.val := by
    rw [pos]; unfold pitch body
    rw [Bool.not_not]
    cases D <;> simp [Ten.shift,sign] <;> ring
  rw [place] at take
  have uDay : u ∈ Set.Icc p q := ⟨(le_self_add.trans au.le),ut.le.trans tq⟩
  have stU := F.ok.stay (e:=L.round) seed F.cap st uDay.1 (uDay.2.trans qb)
  have hl : here e L.c l t := by
    obtain ⟨germ,far,_⟩ := take.born
    have old : e.j.present (body e.j L.c l.val) u := ((installed g).present _ _).mpr
      (take.empty.trans_ne (by decide : Kind.latent ≠ .vac))
    have back : l.val + sign (!D) = k.val := by rw [pos]; cases D <;> simp [sign]
    have live : (e.j.data (donor e.j (body e.j L.c l.val) (!D)) u).kind.live := by
      rw [donorBody,back]
      change (col e.j L.c k.val u).kind.live
      rw [show (col e.j L.c k.val u).kind = .germ from stU.1]; decide
    have capU := (uDay.2.trans qb).trans F.cap
    have seen := (livePort_raw e.waiting.1 (L.home l).inside ((capU.trans e.time).trans le_self_add) (r:=!D) live old).1
    rw [donorBody,back] at seen
    refine ⟨germ,?_⟩
    change ((sight e.j (body e.j L.c l.val) u).side (!D)).2.core.val.addr.val = (col e.j L.c l.val t).core.val.addr.val + sign (!D) at far
    rw [seen] at far
    have label : (e.j.data (body e.j L.c k.val) u).core.val.addr.val = k.val := stU.2.1
    rw [label] at far
    change (col e.j L.c l.val t).core.val.addr.val = l.val
    omega
  have day : t ∈ Set.Icc a b := ⟨ap.trans (uDay.1.trans ut.le),tq.trans qb⟩
  exact alone t ⟨uDay.1.trans ut.le,tq⟩ l armL farL (F.stand seed day hl (by omega))

/-- §21.11. The chosen arm reaches the size at which the stage was counted, or the end of its range, when all but N of the
n steps find the next place open. -/
theorem grows {p : Time} {n N : ℕ} (head : ∀ i : Address e.j.s, ∀ s ∈ Set.Icc p b, stands L.round L.c i s → (col e.j L.c i.val s).dir = D)
    (ap : a ≤ p) (span : p + (n:Time)*((2+stride:ℕ)*e.j.s.high) ≤ b) (arm : onArm D k) (st : stands L.round L.c k p)
    (begin' : 20*S + 3*(e.j.s.plan.R*w) + 20*w ≤ 20*L.age p) (finish : 10*L.age b + (e.j.s.plan.R+230)*w < 10*(S+e.j.s.plan.R*v))
    (safe : ∀ s ∈ Set.Icc p b, ∀ i : Address e.j.s, stands L.round L.c i s → ¬rival (atCol e.j L.c i.val s))
    (dyed : ∀ i : Address e.j.s, dist e.j i ≤ w → Dyed e (body e.j L.c i.val) b)
    (few : ((Finset.range n).filter fun j => ¬L.free D w p j).card ≤ N)
    (room : w + N ≤ dist e.j k + n) :
    ∃ l : Address e.j.s, onArm D l ∧ stands L.round L.c l b ∧
      (w ≤ dist e.j l ∨ if D then germEnd e.j.s true ≤ l.val else l.val ≤ germEnd e.j.s false) := by
  by_contra no
  push Not at no
  have clock (j : ℕ) (h : j ≤ n) : p+(j:Time)*((2+stride:ℕ)*e.j.s.high) ≤ b :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) zero_le) _).trans span
  have one (j : ℕ) : p+(j+1:ℕ)*((2+stride:ℕ)*e.j.s.high) = p+(j:Time)*((2+stride:ℕ)*e.j.s.high) + (2+stride:ℕ)*e.j.s.high := by
    push_cast; ring
  obtain ⟨m,wm,l,armL,far,stl⟩ := walk (fun m j => ∃ l : Address e.j.s, onArm D l ∧ m ≤ dist e.j l ∧
      stands L.round L.c l (p+(j:Time)*((2+stride:ℕ)*e.j.s.high))) (fun j => ¬L.free D w p j) (M:=w) (o:=dist e.j k)
    (fun m j jn ⟨l,x,y,z⟩ => ⟨l,x,y,F.ok.stay (e:=L.round) seed F.cap z (by rw [one]; exact le_self_add) (clock _ jn)⟩)
    (fun m j jn mw good ⟨l,x,y,z⟩ => by
      by_cases more : m+1 ≤ dist e.j l
      · exact ⟨l,x,more,F.ok.stay (e:=L.round) seed F.cap z (by rw [one]; exact le_self_add) (clock _ jn)⟩
      have good := not_not.mp good
      have top := clock (j+1) jn
      have pj : p ≤ p+(j:Time)*((2+stride:ℕ)*e.j.s.high) := le_self_add
      have day (s : Time) (hs : s ∈ Set.Icc (p+(j:Time)*((2+stride:ℕ)*e.j.s.high)) (p+(j+1:ℕ)*((2+stride:ℕ)*e.j.s.high))) : s ∈ Set.Icc p b :=
        ⟨pj.trans hs.1,hs.2.trans top⟩
      have now (s : Time) (hs : s ∈ Set.Icc (p+(j:Time)*((2+stride:ℕ)*e.j.s.high)) (p+(j+1:ℕ)*((2+stride:ℕ)*e.j.s.high))) :
        stands L.round L.c l s := F.ok.stay (e:=L.round) seed F.cap z hs.1 (hs.2.trans top)
      have inside : germEnd e.j.s false < l.val ∧ l.val < germEnd e.j.s true := by
        have h := (no l x (F.ok.stay (e:=L.round) seed F.cap z (clock _ jn.le) le_rfl)).2
        have ends : germEnd e.j.s false < center e.j.s ∧ center e.j.s < germEnd e.j.s true := by
          have q := (stages e.j.s).1
          unfold germEnd center
          simp only [Bool.false_eq_true,ite_false,ite_true]
          omega
        unfold onArm at x
        cases D <;> simp only [Bool.false_eq_true,ite_false,ite_true] at x h <;> omega
      have old := F.ages seed ap pj (clock _ jn.le)
      have young := F.ages seed (ap.trans (day _ ⟨by rw [one]; exact le_self_add,le_rfl⟩).1) top le_rfl
      obtain ⟨l',x',y',z'⟩ := F.step seed (fun i s hs => head i s (day s hs)) (ap.trans pj) (one j).symm top x (by omega) z inside
        (by omega) (by omega) (fun s hs => safe s (day s hs) l (now s hs))
        (by
          have d := dyed l (by omega)
          exact ⟨top.trans F.cap,d.safe,fun x y hx hy s hs t ht => d.hue x y hx hy s (hs.trans top) t (ht.trans top)⟩)
        (fun s hs => good s hs l x (now s hs))
      exact ⟨l',x',by omega,z'⟩)
    ⟨k,arm,le_rfl,by simpa using st⟩ (by convert few) room
  exact absurd (wm.trans far) (not_le.mpr (no l armL (F.ok.stay (e:=L.round) seed F.cap stl (clock _ le_rfl) le_rfl)).1)

end Season
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Season.grows
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Season.heads
