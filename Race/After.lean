module

public import Race.Runs

/-! §21.9. What a cell shows when it bids, who attacks a home, and the time after the first loss of a home: while the old
cells go, there are none farther out than seven times the size of the home, and they show what the home showed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g} {c : ℤ} {i k m : Address e.j.s} {r : Bool} {a b t u v w T : Time}

/-- What a cell at distance d shows when it posts an order: it is past three twentieths of R times its size in its stage,
and it keeps a distance to the end of the stage. -/
structure Bids (R : ℕ) (x : Face) (d : ℕ) : Prop where
  far : d < x.size
  late : 20*x.start + 3*(R*x.size) ≤ 20*x.age
  soon : 10*x.age + R*x.size < 10*x.stop + 212925*d

theorem center_eq (on : here e c k t) : (centerDist (col e.j c k.val t).sprout.toCell).toNat = dist e.j k := by
  change (|(col e.j c k.val t).core.val.addr.val - center e.j.s|).toNat = _
  have label : (col e.j c k.val t).core.val.addr.val = k.val := on.2
  rw [label]
  exact congrArg Int.toNat (Int.abs_eq_natAbs _)

/-- An order was decided on in the last call, by a cell which bids. -/
theorem wished (seed : Seeded) (home : housed e c) (cap : t ≤ e.stop) (on : here e c k t)
    (wish : (col e.j c k.val t).sprout.wish r = .germ) :
    ∃ u ≤ t, t ≤ u + 2*e.j.s.high ∧ here e c k u ∧ Follows (atCol e.j c k.val u) (col e.j c k.val t) ∧
      Bids e.j.s.plan.R (face e c k u) (dist e.j k) := by
  obtain ⟨u,v,_,lag,vt,up,_,_,step,soon⟩ := lastCall (seed g e.j) (home k).inside cap on.1
  change Follows (atCol e.j c k.val u) (col e.j c k.val t) at step
  obtain ⟨old,_,room,_,_,_,_,_,small,_,due⟩ := step.germWants on.1 r wish
  have was : here e c k u := ⟨old,(congrArg Subtype.val (captured step old on.1).1).symm.trans on.2⟩
  refine ⟨u,(le_self_add.trans lag).trans vt,?_,was,step,?_,due,?_⟩
  · exact (soon.trans (add_le_add_left up.le _)).trans_eq (by ring)
  · have := center_eq was
    change centerDist (col e.j c k.val u).sprout.toCell < ((col e.j c k.val u).core.val.size.val:ℤ) at small
    change _ < (col e.j c k.val u).core.val.size.val
    have : 0 ≤ centerDist (col e.j c k.val u).sprout.toCell := abs_nonneg _
    omega
  · have := center_eq was
    change 10*(col e.j c k.val u).core.val.age.val + e.j.s.plan.R*(col e.j c k.val u).core.val.size.val <
      10*(col e.j c k.val u).core.val.stageEnd.val + shiftCost (col e.j c k.val u).sprout at room
    unfold shiftCost at room
    rw [this] at room
    exact room

/-- The stage of a cell which bids does not end in the call after. -/
theorem Bids.after {R d : ℕ} {G : Face → Prop} {x y : Face} (large : 400000000 ≤ R) (b : Bids R x d) (h : Turns R G x y) :
    y.start = x.start ∧ y.stop = x.stop ∧ x.age ≠ x.start ∧ 20*y.start + 3*(R*(d+1)) ≤ 20*y.age ∧
      10*y.age + R*(d+1) ≤ 10*y.stop + 212925*d + 10 := by
  have far := b.far
  have late := b.late
  have soon := b.soon
  have low := h.low
  have high := h.high
  have wide : 400000000*x.size ≤ R*x.size := Nat.mul_le_mul_right _ large
  have more : R*(d+1) ≤ R*x.size := Nat.mul_le_mul_left _ far
  obtain ⟨s,f⟩ := h.keep (by omega)
  exact ⟨s,f,by omega,by omega,by omega⟩

/-- A cell which shows an order is far enough into its stage. -/
theorem wishFar (seed : Seeded) (home : housed e c) (cap : t ≤ e.stop) (on : here e c k t)
    (wish : (col e.j c k.val t).sprout.wish r = .germ) :
    20*(face e c k t).start + 3*(e.j.s.plan.R*(dist e.j k+1)) ≤ 20*(face e c k t).age ∧
      10*(face e c k t).age + e.j.s.plan.R*(dist e.j k+1) ≤ 10*(face e c k t).stop + 212925*dist e.j k + 10 := by
  obtain ⟨u,_,_,was,step,b⟩ := wished seed home cap on wish
  exact (b.after (huge g) (turns was step on)).2.2.2

section fall
variable {S : ℕ} {J : ℕ → Face → Prop}

/-- While a home falls, no cell is just beyond seven times its size. -/
theorem contained (seed : Seeded) (home : housed e c) (cap : b ≤ e.stop) (span : a + 4*e.j.s.high ≤ T)
    (base : ∀ t, a ≤ t → t < T → ∀ i, dist e.j i ≤ 7*S+1 → here e c i t → dist e.j i ≤ S ∧ J 0 (face e c i t))
    (old : ∀ m x, J m x → 20000*S < x.age)
    (next : ∀ m x y, m < 20000*S → J m x → Turns e.j.s.plan.R (fun z => ∃ m ≤ 20000*S, J m z) x y → J (m+1) y)
    (quiet : ∀ m x, J m x → 20*x.start + 3*(e.j.s.plan.R*(7*S+1)) ≤ 20*x.age →
      10*x.age + e.j.s.plan.R*(7*S+1) ≤ 10*x.stop + 212925*(7*S) + 10 → False)
    (fast : b < a + (↑(20000*S+1):Time)*(e.j.s.low/4)) (aw : a ≤ w)
    (core : ∀ s, a ≤ s → s ≤ w → ∀ i, dist e.j i = 0 → here e c i s) :
    ∀ t ∈ Set.Icc a b, ∀ i, dist e.j i = 7*S+1 → ¬here e c i t := by
  intro t ht i out on
  have capT := ht.2.trans cap
  by_cases early : t < T
  · have := (base t ht.1 early i out.le on).1; omega
  have half : a + e.j.s.high ≤ t := by
    refine (add_le_add_right ?_ _).trans (span.trans (not_lt.mp early))
    exact le_mul_of_one_le_left zero_le (by norm_num)
  have H : 0 < e.j.s.high := zero_lt_one.trans_le (high_one e)
  rcases stretch (seed g e.j) (home i).inside capT on half with all|⟨u,v,av,vt,_,uv,up,was,step,tail⟩
  · have less : a + e.j.s.high < T := by
      refine lt_of_lt_of_le ?_ span
      exact add_lt_add_right (lt_mul_of_one_lt_left H (by norm_num)) _
    have := (base _ le_self_add less i out.le (all _ ⟨le_rfl,half⟩)).1
    omega
  have au : a ≤ u := le_of_add_le_add_right (av.le.trans up.le)
  have capU := uv.le.trans (vt.trans capT)
  rcases madeFull seed home.roomy (vt.trans capT) (tail v ⟨le_rfl,vt⟩) uv.le step was with ⟨mid,_⟩|⟨k,r,inw,there,wish,_⟩
  · have : dist e.j i = 0 := by unfold dist; omega
    omega
  obtain ⟨far,soon⟩ := wishFar seed home capU there wish
  have one := inw.2
  have seven : dist e.j k = 7*S := by omega
  rw [seven] at far soon
  have large : 400000000 ≤ e.j.s.plan.R := huge g
  have wide : 400000000*S ≤ e.j.s.plan.R*S := Nat.mul_le_mul_right _ large
  have more : e.j.s.plan.R*(7*S+1) = 7*(e.j.s.plan.R*S) + e.j.s.plan.R := by ring
  rcases remnant (D:=dist e.j k) (N:=20000*S) seed home cap
    ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans span) J
    (fun t lo hi i l on => (base t lo hi i (by omega) on).2) old next fast aw core u
    ⟨au,(uv.le.trans vt).trans ht.2⟩ k le_rfl there with ⟨m,mN,_,p⟩|⟨m,mN,_,young⟩
  · exact quiet m _ p far soon
  · change (face e c k u).age ≤ m at young
    rw [more] at far
    omega

/-- While a home falls and until its center is gone, every cell shows what the whole home showed (J), or it comes from
a center born later. -/
theorem aftermath (seed : Seeded) (home : housed e c) (cap : t ≤ e.stop) (span : a + 4*e.j.s.high ≤ T)
    (tight : T ≤ a + 5*e.j.s.high) (pos : 1 ≤ S)
    (base : ∀ t, a ≤ t → t < T → ∀ i, dist e.j i ≤ 7*S+1 → here e c i t → dist e.j i ≤ S ∧ J 0 (face e c i t))
    (old : ∀ m x, J m x → 20000*S < x.age)
    (next : ∀ m x y, m < 20000*S → J m x → Turns e.j.s.plan.R (fun z => ∃ m ≤ 20000*S, J m z) x y → J (m+1) y)
    (quiet : ∀ m x, J m x → 20*x.start + 3*(e.j.s.plan.R*(7*S+1)) ≤ 20*x.age →
      10*x.age + e.j.s.plan.R*(7*S+1) ≤ 10*x.stop + 212925*(7*S) + 10 → False)
    {n : ℕ} {q : ℕ → Time} {z : ℕ → Address e.j.s} (L : Line₀ e c r n q z) (first : q 0 ≤ T + (S:Time)*slack e.j.s)
    (last : q n = t) (at' : a ≤ t) (aw : a ≤ w) (core : ∀ s, a ≤ s → s ≤ w → ∀ i, dist e.j i = 0 → here e c i s)
    (before : ∀ s, q 0 ≤ s → s < a → ∀ i, dist e.j i = 7*S+1 → ¬here e c i s) :
    n ≤ 7*S ∧ t ≤ a + (2500*S:ℕ)*e.j.s.high ∧
      (∀ s ∈ Set.Icc a t, ∀ i, dist e.j i = 7*S+1 → ¬here e c i s) ∧ ∀ l, dist e.j l ≤ n → here e c l t →
      (∃ m ≤ 20000*S, J m (face e c l t)) ∨ ∃ m : ℕ, w + (m:Time)*(e.j.s.low/4) ≤ t ∧ ageAt e c l t ≤ m := by
  have slk : slack e.j.s = 269*e.j.s.high := by
    unfold slack drain; rw [show p₁ = 132 by rfl]; push_cast; ring
  have S1 : (1:Time) ≤ S := by exact_mod_cast pos
  have H1 := high_one e
  have ratio : 2*e.j.s.high ≤ 3*e.j.s.low := (limits e.j.s).2.2.2.2
  have fast (b : Time) (h : b ≤ a + (2500*S:ℕ)*e.j.s.high) : b < a + (↑(20000*S+1):Time)*(e.j.s.low/4) := by
    refine h.trans_lt (add_lt_add_right ?_ a)
    push_cast
    rify at ratio H1 S1 ⊢
    nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ S) (by linarith : (0:ℝ) ≤ 3*(e.j.s.low:ℝ)-2*e.j.s.high)]
  have mono : ∀ m ≤ n, q m ≤ t := fun m mn => (L.span mn le_rfl).1.trans_eq last
  have all : ∀ m ≤ n, m ≤ 7*S+1 → q m ≤ a + (2500*S:ℕ)*e.j.s.high := by
    intro m mn far
    have run := (L.span (Nat.zero_le m) mn).2.1
    refine run.trans ((add_le_add_left (first.trans (add_le_add_left tight _)) _).trans ?_)
    have cast : ((m-0:ℕ):Time) ≤ 7*S+1 := by exact_mod_cast (by omega : m-0 ≤ 7*S+1)
    refine (add_le_add_right (mul_le_mul_of_nonneg_right cast zero_le) _).trans ?_
    rw [slk,add_assoc,add_assoc]
    refine add_le_add_right ?_ a
    push_cast
    rify at H1 S1 ⊢
    nlinarith
  have far : n ≤ 7*S := by
    by_contra! out
    have on := L.on (7*S+1) out
    have fr := L.far (7*S+1) out
    rcases lt_or_ge (q (7*S+1)) a with early|late
    · exact before _ (L.span (Nat.zero_le _) out).1 early _ fr on
    · exact contained seed home ((mono _ out).trans cap) span base old next quiet (fast _ (all _ out le_rfl)) aw core _
        ⟨late,le_rfl⟩ _ fr on
  have late := all n le_rfl (by omega)
  rw [last] at late
  refine ⟨far,late,contained seed home cap span base old next quiet (fast t late) aw core,fun l near' on => ?_⟩
  rcases remnant (D:=n) (N:=20000*S) seed home cap
    ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans span) J
    (fun t lo hi i l on => (base t lo hi i (by omega) on).2) old next (fast t late) aw core t ⟨at',le_rfl⟩ l near' on with
    ⟨m,mN,_,p⟩|⟨m,_,hm,young⟩
  · exact .inl ⟨m,mN,p⟩
  · exact .inr ⟨m,hm,young⟩

end fall

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.contained
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.aftermath
