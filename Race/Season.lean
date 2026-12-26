module

public import Race.Census

/-! §21.11. One stage of a home: how the extents and the direction spread through it, and when a new cell can be born. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g} {c : ℤ} {i k l m : Address e.j.s} {r : Bool} {a b s t u v w T : Time} {L : Life e}

namespace Life

/-- The last read of a cell which has stood for two calls. -/
theorem reads (seed : Seeded) (cap : t ≤ e.stop) (ok : L.sound t) (was : stands L.round L.c k s) (span : s + 2*e.j.s.high ≤ t) :
    ∃ u, s ≤ u ∧ u < t ∧ t ≤ u + 2*e.j.s.high ∧ ⌊u⌋₊ < ⌊t⌋₊ ∧ stands L.round L.c k u ∧ stands L.round L.c k t ∧
      Follows (atCol e.j L.c k.val u) (col e.j L.c k.val t) := by
  have low : s ≤ t := le_self_add.trans span
  have now : stands L.round L.c k t := ok.stay (e:=L.round) seed cap was low le_rfl
  obtain ⟨u,v,older,lag,vt,up,_,_,step,soon⟩ := lastCall (seed g e.j) (L.home k).inside cap now.1
  have near' : t ≤ u + 2*e.j.s.high := by
    refine (soon.trans (add_le_add_left up.le _)).trans_eq ?_
    ring
  have su : s ≤ u := le_of_add_le_add_right (span.trans near')
  have less : ⌊u⌋₊ < ⌊t⌋₊ := older.trans_le (Nat.floor_mono vt)
  have ut : u < t := by
    by_contra! no
    exact absurd (Nat.floor_mono no) (not_le.mpr less)
  exact ⟨u,su,ut,near',less,ok.stay (e:=L.round) seed cap was su ut.le,now,step⟩

/-- The extents reach inward by one cell with each call. -/
theorem spread (seed : Seeded) (cap : t ≤ e.stop) (ok : L.sound t) (st : stands L.round L.c k s) (arm : onArm r k)
    (side : onArm r i) {d : ℕ} (near' : dist e.j k = dist e.j i + d) (span : s + (2*d:ℕ)*e.j.s.high ≤ t) :
    further r k.val (limitAt e L.c i t r) := by
  induction d generalizing i t with
  | zero =>
    have st' := ok.stay (e:=L.round) seed cap st (le_self_add.trans span) le_rfl
    have eq : i = k := by
      apply Subtype.ext
      unfold dist at near'
      unfold onArm at arm side
      cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true] at arm side <;> omega
    subst eq
    have good := strictStage seed g e _ (L.home.roomy i) t cap st'.1
    have low := good.2.2.2.1
    have high := good.2.2.2.2
    have label : (col e.j L.c i.val t).core.val.addr.val = i.val := st'.2.1
    change (col e.j L.c i.val t).core.val.addr.val ≤ _ at high
    change ((col e.j L.c i.val t).ends false).val ≤ (col e.j L.c i.val t).core.val.addr.val at low
    rw [label] at low high
    unfold further limitAt
    cases r
    · exact low
    · exact high
  | succ d ih =>
    have more : s + (2*d:ℕ)*e.j.s.high + 2*e.j.s.high ≤ t := by
      refine le_trans (le_of_eq ?_) span
      push_cast; ring
    have base := le_self_add.trans more
    have low : s ≤ t := le_self_add.trans base
    have there := filled (e:=L.round) (k:=i) seed (base.trans cap) (ok.earlier base)
      (ok.stay (e:=L.round) seed cap st le_self_add base) arm side (by change dist e.j i ≤ dist e.j k; omega)
    obtain ⟨u,su,ut,_,_,was,now,step⟩ := L.reads seed cap ok there more
    have okU := ok.earlier ut.le
    have capU := ut.le.trans cap
    have stK := ok.stay (e:=L.round) seed cap st (le_self_add.trans su) ut.le
    have range := k.property
    obtain ⟨l,pos⟩ : ∃ l : Address e.j.s, l.val = i.val + sign r := by
      refine ⟨⟨i.val+sign r,?_⟩,rfl⟩
      have own := i.property
      unfold dist at near'
      unfold onArm at arm side
      rw [Set.mem_Ico] at range own ⊢
      cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at arm side ⊢ <;> omega
    obtain ⟨armL,farL⟩ := next_arm pos side
    have stL := filled (e:=L.round) (k:=l) seed capU okU stK arm armL (by change dist e.j l ≤ dist e.j k; omega)
    have far := ih (i:=l) capU okU armL (by omega) su
    obtain ⟨seen,at'⟩ := seesNext (L.home i).inside capU ⟨was.1,was.2.1⟩ ⟨stL.1,stL.2.1⟩ pos
      (oneHue (e:=L.round) seed capU okU stL side pos)
    have eq : limitAt e L.c i t r = limitAt e L.c l u r := by
      unfold limitAt
      rw [(readout step was.1 now.1).1,←at']
      exact congrArg Subtype.val (ite_eq_left ⟨was.1,seen.1,seen.2.1,seen.2.2⟩)
    rw [eq]
    exact far

/-- When the last cell of an arm has stood long enough, the extents of every inner cell name it. -/
theorem outermost (seed : Seeded) (cap : t ≤ e.stop) (ok : L.sound t) (st : stands L.round L.c k s) (arm : onArm r k)
    (side : onArm r i) {d : ℕ} (near' : dist e.j k = dist e.j i + d) (span : s + (2*d:ℕ)*e.j.s.high ≤ t)
    (last : ∀ l : Address e.j.s, onArm r l → dist e.j l = dist e.j k + 1 → ¬stands L.round L.c l t) : limitAt e L.c i t r = k.val := by
  have far := L.spread seed cap ok st arm side near' span
  have low := le_self_add.trans span
  have stK := ok.stay (e:=L.round) seed cap st low le_rfl
  have stI := filled (e:=L.round) (k:=i) seed cap ok stK arm side (by change dist e.j i ≤ dist e.j k; omega)
  obtain ⟨j,stJ,eq⟩ : ∃ j : Address e.j.s, stands L.round L.c j t ∧ j.val = limitAt e L.c i t r :=
    endpointAt (e:=L.round) seed cap ok stI r
  rw [←eq] at far ⊢
  by_contra no
  have armJ : onArm r j := by
    unfold further at far; unfold onArm at arm ⊢
    cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true] at arm far ⊢ <;> omega
  have beyond : dist e.j k + 1 ≤ dist e.j j := by
    unfold further at far; unfold onArm at arm armJ; unfold dist
    cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true] at arm armJ far <;> omega
  obtain ⟨l,pos⟩ : ∃ l : Address e.j.s, l.val = k.val + sign r := by
    refine ⟨⟨k.val+sign r,?_⟩,rfl⟩
    have a := k.property
    have b := j.property
    unfold dist at beyond
    unfold onArm at arm armJ
    rw [Set.mem_Ico] at a b ⊢
    cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at arm armJ ⊢ <;> omega
  obtain ⟨armL,farL⟩ := next_arm pos arm
  exact last l armL farL (filled (e:=L.round) (k:=l) seed cap ok stJ armJ armL (by change dist e.j l ≤ dist e.j j; omega))

/-- The arm which the center chooses, from its extents. -/
def choice {s : Level} (x : Ends s) : Bool := decide ((x false).val = germEnd s false ∨
  ((x true).val ≠ germEnd s true ∧ spanTo x true ≤ spanTo x false))

/-- The choice of the center reaches the cells one by one, and stays when growth begins. -/
theorem dirs (seed : Seeded) (cap : b ≤ e.stop) (ok : L.sound b) {D : Bool}
    (base : ∀ s ∈ Set.Icc a b, stands L.round L.c L.m s → ¬gGrowing (col e.j L.c L.m.val s).sprout.toCell → choice (col e.j L.c L.m.val s).ends = D)
    (calm : ∀ i : Address e.j.s, stands L.round L.c i a → ∀ s ∈ Set.Icc a (a+(2*(dist e.j i+1):ℕ)*e.j.s.high), s ≤ b → ¬gGrowing (col e.j L.c i.val s).sprout.toCell)
    (st : stands L.round L.c i a) (lo : a+(2*(dist e.j i+1):ℕ)*e.j.s.high ≤ t) (hi : t ≤ b) : (col e.j L.c i.val t).dir = D := by
  suffices ∀ n : ℕ, ∀ t : Time, ⌊t⌋₊ = n → ∀ i : Address e.j.s, stands L.round L.c i a → a+(2*(dist e.j i+1):ℕ)*e.j.s.high ≤ t → t ≤ b →
      (col e.j L.c i.val t).dir = D from this _ t rfl i st lo hi
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t date i st lo hi
    have capT := hi.trans cap
    have okT := ok.earlier hi
    have split : a+(2*(dist e.j i+1):ℕ)*e.j.s.high = a + (2*dist e.j i:ℕ)*e.j.s.high + 2*e.j.s.high := by push_cast; ring
    rw [split] at lo
    obtain ⟨u,su,ut,_,less,was,now,step⟩ := L.reads seed capT okT
      (ok.stay (e:=L.round) seed cap st le_self_add ((le_self_add.trans lo).trans hi)) lo
    have au : a ≤ u := le_self_add.trans su
    have ub := ut.le.trans hi
    rw [updateDir step was.1 now.1,dirStep]
    by_cases grow : gGrowing (col e.j L.c i.val u).sprout.toCell
    · refine (ite_eq_right fun h => h.2 grow).trans (ih _ (less.trans_eq date) u rfl i st ?_ ub)
      by_contra! early
      exact calm i st u ⟨au,early.le⟩ ub grow
    rw [ite_eq_left ⟨was.1,grow⟩]
    have label : (col e.j L.c i.val u).core.val.addr.val = i.val := was.2.1
    by_cases mid : i.val = center e.j.s
    · refine (ite_eq_left (label.trans mid)).trans ?_
      have : i = L.m := Subtype.ext (mid.trans L.born.mid.symm)
      subst this
      exact base u ⟨au,ub⟩ was grow
    refine (ite_eq_right fun h => mid (label.symm.trans h)).trans ?_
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
    have capU := ub.trans cap
    have okU := ok.earlier ub
    have stK := filled (e:=L.round) (k:=k) seed capU okU was arm armK (by change dist e.j k ≤ dist e.j i; omega)
    have stKa := filled (e:=L.round) (k:=k) seed (au.trans capU) (ok.earlier (au.trans ub)) st arm armK (by change dist e.j k ≤ dist e.j i; omega)
    have side := (seesNext (l:=k) (r:=!r) (L.home i).inside capU ⟨was.1,was.2.1⟩ ⟨stK.1,stK.2.1⟩
      (by cases r <;> simp [sign] at hk ⊢ <;> omega) (oneHue (e:=L.round) seed capU okU was armK hk).symm).2
    change ((atCol e.j L.c i.val u).side (decide ((col e.j L.c i.val u).core.val.addr.val < center e.j.s))).2.dir = D
    rw [way,side]
    refine ih _ (less.trans_eq date) u rfl k stKa ?_ ub
    rw [show dist e.j k + 1 = dist e.j i by omega]
    exact su

end Life

/-- A piece [a,b] of one stage of a whole home, after all cells have entered it, with the bit up. The stage starts at the
age S and has the length R*v. From the count on the size is w. -/
structure Season (L : Life e) (S v w : ℕ) (a b : Time) : Prop where
  lo : (↑(L.b+1):Time) ≤ a
  ab : a ≤ b
  cap : b ≤ e.stop
  ok : L.sound b
  late : (L.b:Time) + 4096*(w:Time)*e.j.s.high ≤ a
  inn : S + w < L.age a
  hi : w ≤ 2*v+1
  phase : ∀ t ∈ Set.Icc a b, Phase e.j.s.plan.R (L.age t) (L.tag t) v
  start : ∀ t ∈ Set.Icc a b, (L.tag t).start = S
  narrow : ∀ t ∈ Set.Icc a b, (L.tag t).width ≤ w
  width : ∀ t ∈ Set.Icc a b, S + e.j.s.plan.R*v/10 ≤ L.age t + 1 → (L.tag t).width = w
  bit : ∀ t ∈ Set.Icc a b, (face e L.c L.m t).bit = true

namespace Season
variable {S v w : ℕ} (F : Season L S v w a b) (seed : Seeded)
include F seed

theorem ages (at' : a ≤ s) (st : s ≤ t) (tb : t ≤ b) : L.age s ≤ L.age t :=
  Run.agesTo seed L (F.lo.trans at') st (tb.trans F.cap) (F.ok.earlier tb)

theorem cell (day : t ∈ Set.Icc a b) (st : stands L.round L.c i t) :
    dist e.j i ≤ w ∧ (face e L.c i t).age ≤ L.age t ∧ L.age t ≤ (face e L.c i t).age + dist e.j i ∧ (face e L.c i t).start = S ∧
      (face e L.c i t).stop = S + e.j.s.plan.R*v ∧ ((face e L.c i t).age + 1 < S + e.j.s.plan.R*v/10 → (face e L.c i t).size = v) ∧
      (S + e.j.s.plan.R*v/10 ≤ (face e L.c i t).age + 1 → (face e L.c i t).size = w) ∧ (face e L.c i t).bit = true := by
  have lo := F.lo.trans day.1
  have cap := day.2.trans F.cap
  have ok := F.ok.earlier day.2
  have p := F.phase t day
  have S0 := F.start t day
  have older := F.ages seed le_rfl day.1 day.2
  have inn := F.inn
  have narrow := F.narrow t day
  obtain ⟨below,above,near'⟩ := L.ages seed lo cap ok st
  have same : (face e L.c i t).age = ageAt e L.c i t := rfl
  have span := p.span
  have gate : (L.tag t).gate = S + e.j.s.plan.R*v/10 := by unfold Stamp.gate; rw [span,S0,Nat.add_sub_cancel_left]
  obtain ⟨h1,h2,h3,h4⟩ := L.entered seed lo cap ok st p (by omega)
  rw [gate] at h3 h4
  refine ⟨near'.trans narrow,below,above,h1.trans S0,by omega,h3,fun h => (h4 h).trans (F.width t day ?_),
    (L.bit seed lo cap ok st (by omega)).trans (F.bit t day)⟩
  omega

omit seed in
theorem stand (_seed : Seeded) (day : t ∈ Set.Icc a b) (on : here e L.c i t) (near' : dist e.j i ≤ w) : stands L.round L.c i t :=
  L.stand i on (le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast near')
    (by norm_num)) zero_le) _) (F.late.trans day.1))

/-- A cell which was not there has been called by the next inner one. -/
theorem born (as : a + 3*e.j.s.high ≤ s) (ts : s ≤ t) (tb : t ≤ b) (st : stands L.round L.c l t) (no : ¬here e L.c l s) :
    ∃ (k : Address e.j.s) (r : Bool) (q : Time), inward l k (!r) ∧ q ∈ Set.Icc a b ∧ q < t ∧ s ≤ q + 3*e.j.s.high ∧ stands L.round L.c k q ∧
      germWants (col e.j L.c k.val q).sprout r := by
  have as' := le_self_add.trans as
  have cap := tb.trans F.cap
  have H : 0 < e.j.s.high := zero_lt_one.trans_le (high_one e)
  have off : dist e.j l ≠ 0 := by
    intro zero
    have : l = L.m := Subtype.ext (by have := L.zero; have := L.born.mid; unfold dist at *; omega)
    subst this
    have := L.core seed (F.lo.trans as') (ts.trans cap) (F.ok.earlier (ts.trans tb))
    exact no ⟨this.1,this.2.1⟩
  have near' := (F.cell seed ⟨as'.trans ts,tb⟩ st).1
  rcases stretch (seed g e.j) (L.home l).inside cap (p:=l.val) ⟨st.1,st.2.1⟩ ts with all|⟨u,v,sv,vt,_,uv,vu,was,step,all⟩
  · exact (no (all s ⟨le_rfl,ts⟩)).elim
  rcases madeFull seed L.home.roomy (vt.trans cap) (all v ⟨le_rfl,vt⟩) uv.le step was with ⟨mid,_⟩|⟨k,r,inw,there,wish,_⟩
  · unfold dist at off; omega
  have ut := uv.le.trans vt
  have su : s ≤ u + e.j.s.high := (sv.trans vu).le
  obtain ⟨q,q',older,lag,qu,up,_,_,read,soon⟩ := lastCall (seed g e.j) (L.home k).inside (ut.trans cap) there.1
  have qu' : u ≤ q + 2*e.j.s.high := by
    refine (soon.trans (add_le_add_left up.le _)).trans_eq ?_
    ring
  have sq : s ≤ q + 3*e.j.s.high := by
    refine (su.trans (add_le_add_left qu' _)).trans_eq ?_
    ring
  have aq : a ≤ q := le_of_add_le_add_right (as.trans sq)
  have less : q < u := by
    by_contra! back
    exact absurd (Nat.floor_mono back) (not_le.mpr (older.trans_le (Nat.floor_mono qu)))
  have want := read.germWants there.1 (!r) wish
  have onQ : (col e.j L.c k.val q).kind = .germ := want.1
  obtain ⟨addr,_,_⟩ := captured read onQ there.1
  have hq : here e L.c k q := ⟨onQ,(congrArg Subtype.val addr).symm.trans there.2⟩
  have day : q ∈ Set.Icc a b := ⟨aq,less.le.trans (ut.trans tb)⟩
  exact ⟨k,!r,q,by rwa [Bool.not_not],day,less.trans_le ut,sq,F.stand seed day hq (by have := inw.2; omega),want⟩

/-- Nothing is born before the growing time. -/
theorem quiet (as : a + 3*e.j.s.high ≤ s) (ts : s ≤ t) (tb : t ≤ b) (st : stands L.round L.c l t)
    (early : 20*L.age t < 20*S + 3*(e.j.s.plan.R*w)) : stands L.round L.c l s := by
  have near' := (F.cell seed ⟨(le_self_add.trans as).trans ts,tb⟩ st).1
  refine F.stand seed ⟨le_self_add.trans as,ts.trans tb⟩ ?_ near'
  by_contra no
  obtain ⟨k,r,q,_,day,qt,_,stk,want⟩ := F.born seed as ts tb st no
  obtain ⟨_,below,_,h1,h2,h3,h4,_⟩ := F.cell seed day stk
  obtain ⟨_,grow,_,_,_,_,_,_,_,_,due⟩ := want
  have up := F.ages seed day.1 qt.le tb
  change (face e L.c k q).start + e.j.s.plan.R*(face e L.c k q).size/10 ≤ (face e L.c k q).age ∧ _ at grow
  change 20*(face e L.c k q).start + 3*(e.j.s.plan.R*(face e L.c k q).size) ≤ 20*(face e L.c k q).age at due
  have grow := grow.1
  rcases Nat.lt_or_ge ((face e L.c k q).age + 1) (S + e.j.s.plan.R*v/10) with g|g
  · rw [h3 g] at grow; omega
  · rw [h4 g] at due; omega

end Season
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
