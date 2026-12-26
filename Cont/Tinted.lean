module

public import Cont.Hue

/-! **A window for one class of claims.** Conversions are allowed, but not into the class. This is `Mine.Window` to `Mine.Lives` again, with
the class in the place of all claims. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m u w u' w' b e : ℕ} {t v : Time} {dir : Bool} {κ : ℕ → ℤ → Prop}

/-- The conditions of the window for the class. -/
structure Tint (j : Stage p d) (z : ℤ) (a N : ℕ) (κ : ℕ → ℤ → Prop) : Prop where
  fund : funded j.s
  warm : 6*highN j.s ≤ a
  tests : ∀ k : ℤ, -2 ≤ k → k ≤ j.s.Q+1 → ∀ v : Time, date a 0 ≤ v+4*j.s.high → v ≤ date a N →
    tested j.A ⟨pt j z k,v⟩ ∧ guard j.A.M j.A.h (pt j z k) v true
  /-- No other kind turns into a claim of the class. -/
  graft : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → ∀ (u : Time) (n : ℕ), n ≤ N → PhysicalRead j.A (pt j z k) u (date a n) →
    ¬member j.A (pt j z k) u → claim j z k (date a n) → κ n k → (j.A.F (j.A.h (pt j z k) u)).kind = .latent
  /-- No claim of the class meets a partner of another kind on an inner side. -/
  pure : ∀ (k : ℤ) (dir : Bool) (n : ℕ), n ≤ N → claim j z k (date a n) → κ n k →
    ¬endCell dir (j.A.F (j.A.h (pt j z k) (date a n))).toHead → j.contact (pt j z k) dir (date a n) →
    member j.A (Gap15.near j.A (pt j z k) dir) (date a n)
  link : ∀ {n k}, n ≤ N → touch j z a n k → (κ n k ↔ κ n (k+1))
  keep : ∀ {n k}, n < N → claim j z k (date a n) → claim j z k (date a (n+1)) → (κ n k ↔ κ (n+1) k)
  off : ∀ {n k}, n ≤ N → retires j z k (date a n) → ¬κ n k

namespace Tint

theorem hue (W : Tint j z a N κ) : Hue j z a N κ 0 := ⟨fun _ => W.link,fun _ => W.keep,fun _ => W.off⟩

theorem same (W : Tint j z a N κ) (mn : m ≤ n) (nN : n ≤ N) (all : ∀ q, m ≤ q → q ≤ n → claim j z k (date a q)) :
    κ m k ↔ κ n k := W.hue.run (Nat.zero_le _) mn nN all

/-- A switch which starts or ends a member has a real read. -/
theorem read_of (W : Tint j z a N κ) (k0 : -2 ≤ k) (kQ : k ≤ j.s.Q+1) (nN : n+1 ≤ N)
    (sw : switch j.A.h (pt j z k) (date a (n+1)))
    (live : member j.A (pt j z k) (date a n) ∨ member j.A (pt j z k) (date a (n+1))) :
    ∃ u : Time, PhysicalRead j.A (pt j z k) u (date a (n+1)) ∧ u+j.A.M.P.lower/4 ≤ date a (n+1) := by
  have g := j.ground
  have pos : (0:Time) < date a (n+1) := by unfold date; exact_mod_cast Nat.succ_pos _
  obtain ⟨w,start,next,_⟩ := prior g.regular.finite pos sw
  have test := W.tests k k0 kQ (date a (n+1)) ((date_le.mpr (Nat.zero_le _)).trans le_self_add) (date_le.mpr nN)
  have old : j.A.M.L.present (j.A.h (pt j z k) w) := by
    rcases live with h|h
    · have wn : w ≤ date a n := by
        obtain ⟨m,rfl⟩ := switches_integer j.gridline start
        have := next.1
        unfold date at this ⊢
        rw [Nat.cast_lt] at this
        rw [Nat.cast_le]
        omega
      have l : (j.A.F (j.A.h (pt j z k) (date a n))).kind.live := by
        have h : (j.A.F (j.A.h (pt j z k) (date a n))).kind = .member := h
        rw [h]; trivial
      rw [throughout g.regular.right next wn (date_lt.mpr (Nat.lt_succ_self n))] at l
      exact (g.letters _ l).1
    · have y : (atCell j.A ⟨pt j z k,date a (n+1)⟩).kind.live := by
        have h : (atCell j.A ⟨pt j z k,date a (n+1)⟩).kind = .member := h
        rw [h]; trivial
      rcases Fifteen.prior_live j.A g test.1 y with ⟨q,_⟩|⟨r,hr,r₀⟩
      · exact (pos.ne' q).elim
      have pred₀ : leftValue j.A.h (pt j z k) (date a (n+1)) (j.A.h (pt j z k) w) :=
        ⟨w,next.1,fun _ l₀ d₀ => throughout g.regular.right next l₀.le d₀⟩
      rwa [left_unique pred₀ hr]
  obtain ⟨u,wu,lag,short,eq,call⟩ := observation g.tests g.regular.right g.regular.finite start next old test.2
  have ub := (lt_add_of_pos_right u (div_pos j.A.M.P.pos (by norm_num) : 0 < j.A.M.P.lower/4)).trans_le lag
  exact ⟨u,⟨ub,short,call,fun _ d z => (throughout g.regular.right next (wu.le.trans d) z).trans eq.symm,
    fun _ p z q => z.not_ge (next.2.2 _ (wu.trans p) q)⟩,lag⟩

variable (W : Tint j z a N κ)
include W

/-- A switch which starts or ends a member is a call. -/
theorem call_of (k0 : -2 ≤ k) (kQ : k ≤ j.s.Q+1) (late : highN j.s ≤ n+1) (nN : n+1 ≤ N)
    (sw : switch j.A.h (pt j z k) (date a (n+1)))
    (live : member j.A (pt j z k) (date a n) ∨ member j.A (pt j z k) (date a (n+1))) : ∃ u, Call j z a k u (n+1) := by
  obtain ⟨t,r,lag⟩ := W.read_of k0 kQ nN sw live
  have := (PhysicalRead.floor r lag).2.2.1
  exact ⟨⌊t⌋₊-a,sw,t,r,lag,by omega⟩

theorem guards (k0 : -2 ≤ k) (kQ : k ≤ j.s.Q+1) (l : date a 0 ≤ t) (h : t ≤ date a N) :
    guard j.A.M j.A.h (pt j z k) t true := (W.tests k k0 kQ t (l.trans le_self_add) h).2

theorem sees (k0 : -2 ≤ k) (kQ : k ≤ j.s.Q+1) (l : date a 0 ≤ t) (h : t ≤ date a N) : viewed j.A (pt j z k) t := by
  intro v e f
  refine W.tests k k0 kQ v (l.trans (f.le.trans ?_)) (e.trans h)
  exact add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 4)) _

theorem run (k0 : -2 ≤ k) (kQ : k ≤ j.s.Q+1) (mn : m ≤ n) (nN : n ≤ N)
    (all : ∀ i, m ≤ i → i ≤ n → member j.A (pt j z k) (date a i)) :
    MemberRun j.A (pt j z k) (date a m) (date a n) := by
  refine ⟨j.ground,date_le.mpr mn,fun t h => ?_,fun t h => W.guards k0 kQ
    ((date_le.mpr (Nat.zero_le _)).trans h.1) (h.2.trans (date_le.mpr nN))⟩
  obtain ⟨i,l,e,_,s⟩ := grid_of (j := j) h.1 h.2
  unfold member
  rw [s]
  exact all i l e

/-- The address stays for a whole life. -/
theorem kept (k0 : -2 ≤ k) (kQ : k ≤ j.s.Q+1) (mn : m ≤ n) (nN : n ≤ N)
    (all : ∀ i, m ≤ i → i ≤ n → member j.A (pt j z k) (date a i)) (c : claim j z k (date a n)) {i : ℕ}
    (l : m ≤ i) (h : i ≤ n) : claim j z k (date a i) := by
  have r := W.run k0 kQ mn nN all
  have e := (j.stored W.fund r (date_le.mpr l) (date_le.mpr h)).trans
    (j.stored W.fund r (date_le.mpr mn) le_rfl).symm
  exact ⟨all i l h,by rw [e]; exact c.2⟩

/-- The last life up to a date. -/
theorem life (k0 : -2 ≤ k) (kQ : k ≤ j.s.Q+1) (nN : n ≤ N) (c : claim j z k (date a n)) :
    ∃ m ≤ n, (∀ i, m ≤ i → i ≤ n → claim j z k (date a i)) ∧
      (m = 0 ∨ ∃ m', m = m'+1 ∧ ¬member j.A (pt j z k) (date a m')) := by
  suffices h : ∃ m ≤ n, (∀ i, m ≤ i → i ≤ n → member j.A (pt j z k) (date a i)) ∧
      (m = 0 ∨ ∃ m', m = m'+1 ∧ ¬member j.A (pt j z k) (date a m')) by
    obtain ⟨m,mn,all,e⟩ := h
    exact ⟨m,mn,fun i l h => W.kept k0 kQ mn nN all c l h,e⟩
  replace c := c.1
  clear nN
  induction n with
  | zero => exact ⟨0,le_rfl,fun i _ h => by rwa [Nat.le_zero.mp h],.inl rfl⟩
  | succ n ih =>
    by_cases b : member j.A (pt j z k) (date a n)
    · obtain ⟨m,mn,all,e⟩ := ih b
      refine ⟨m,by omega,fun i l h => ?_,e⟩
      rcases Nat.lt_or_ge n i with q|q
      · rwa [show i = n+1 by omega]
      · exact all i l q
    · exact ⟨n+1,le_rfl,fun i l h => by rwa [show i = n+1 by omega],.inr ⟨n,rfl,b⟩⟩

theorem front (k0 : 0 ≤ k) (kQ : k < j.s.Q) : FrontTests j.A (pt j z k) (date a 0) (date a N) := by
  refine ⟨?_,fun y hy v l h => ?_⟩
  · have := W.warm
    change 3*((highN j.s:ℕ):Time) ≤ ((a+0:ℕ):Time)
    exact_mod_cast (by omega : 3*highN j.s ≤ a+0)
  · have big : date a 0 ≤ v+4*j.s.high := l.le.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 4) zero_le) _)
    rcases hy with rfl|⟨i,rfl⟩
    · exact W.tests k (by omega) (by omega) v big h
    cases i
    · rw [near_left]; exact W.tests _ (by omega) (by omega) v big h
    · rw [near_right]; exact W.tests _ (by omega) (by omega) v big h

/-- The call which wrote the present state of a member. -/
theorem last_call (k0 : -2 ≤ k) (kQ : k ≤ j.s.Q+1) (late : 2*highN j.s ≤ n) (nN : n ≤ N)
    (on : member j.A (pt j z k) (date a n)) :
    ∃ u w, Call j z a k u w ∧ w ≤ n ∧ n < w+highN j.s ∧
      ∀ m, w ≤ m → m ≤ n → j.A.h (pt j z k) (date a m) = j.A.h (pt j z k) (date a w) := by
  have live : (j.A.F (j.A.h (pt j z k) (date a n))).kind.live := by
    rw [show (j.A.F _).kind = .member from on]; trivial
  have big : j.A.M.P.upper ≤ date a n := by
    change ((highN j.s:ℕ):Time) ≤ ((a+n:ℕ):Time)
    exact_mod_cast (by omega : highN j.s ≤ a+n)
  obtain ⟨b,bn,lim,sb⟩ := recent_live j.ground (W.sees k0 kQ (date_le.mpr (Nat.zero_le _)) (date_le.mpr nN)) live big
  obtain ⟨v,vn,sv,same,last⟩ := latest j.ground.regular.right j.ground.regular.finite (pt j z k) (date a n)
  have bv := last b bn sb
  obtain ⟨q,rfl⟩ := switches_integer j.gridline sv
  have q1 : q ≤ a+n := by unfold date at vn; exact_mod_cast vn
  have q2 : a+n < q+highN j.s := by
    have : ((a+n:ℕ):Time) < ((q+highN j.s:ℕ):Time) := by
      rw [Nat.cast_add q]
      exact lim.trans_le (add_le_add_left bv _)
    exact_mod_cast this
  obtain ⟨w,rfl⟩ : ∃ w, q = a+(w+1) := ⟨q-a-1,by have := lag_pos j.s; have := lag_high j.s; omega⟩
  have stay (m : ℕ) (l : w+1 ≤ m) (h : m ≤ n) :
      j.A.h (pt j z k) (date a m) = j.A.h (pt j z k) (date a (w+1)) := by
    by_contra ne
    obtain ⟨x,x1,x2,sx⟩ := change_between j.ground.regular.right (date_le.mpr l) ne
    exact x1.not_ge (last x (x2.trans (date_le.mpr h)) sx)
  obtain ⟨u,c⟩ := W.call_of k0 kQ (n := w) (by omega) (by omega) sv
    (.inr (by unfold member at on ⊢; rwa [←stay n (by omega) le_rfl]))
  exact ⟨u,w+1,c,by omega,by omega,stay⟩

/-- Two switches around the life of a member are a lower dwell apart. -/
theorem apart (k0 : -2 ≤ k) (kQ : k ≤ j.s.Q+1) (c : Call j z a k u w) (c' : Call j z a k u' w') (lt : w < w')
    (w'N : w' ≤ N) (live : member j.A (pt j z k) (date a u') ∨ member j.A (pt j z k) (date a w')) :
    w ≤ u' ∧ w+lowN j.s ≤ w' := by
  obtain ⟨_,_,held,quiet⟩ := c'.spread
  refine ⟨le_of_not_gt fun h => quiet w h lt c.sw,?_⟩
  obtain ⟨n,rfl⟩ : ∃ n, w' = n+1 := ⟨w'-1,by omega⟩
  have g := j.ground
  have pos : (0:Time) < date a (n+1) := by unfold date; exact_mod_cast Nat.succ_pos _
  obtain ⟨v,start,next,last⟩ := prior g.regular.finite pos c'.sw
  have test := W.tests k k0 kQ (date a (n+1)) ((date_le.mpr (Nat.zero_le _)).trans le_self_add) (date_le.mpr w'N)
  have un := c'.lt
  have wv := last _ (date_lt.mpr lt) c.sw
  have old : j.A.M.L.present (j.A.h (pt j z k) v) := by
    rcases live with h|h
    · have vn : v ≤ date a n := by
        obtain ⟨m,rfl⟩ := switches_integer j.gridline start
        have := next.1
        unfold date at this ⊢
        rw [Nat.cast_lt] at this
        rw [Nat.cast_le]
        omega
      have l : (j.A.F (j.A.h (pt j z k) (date a n))).kind.live := by
        rw [held n (by omega) (by omega),show (j.A.F _).kind = .member from h]; trivial
      rw [throughout g.regular.right next vn (date_lt.mpr (Nat.lt_succ_self n))] at l
      exact (g.letters _ l).1
    · have y : (atCell j.A ⟨pt j z k,date a (n+1)⟩).kind.live := by
        rw [show (atCell j.A ⟨pt j z k,date a (n+1)⟩).kind = .member from h]; trivial
      rcases Fifteen.prior_live j.A g test.1 y with ⟨q,_⟩|⟨r,hr,r₀⟩
      · exact (pos.ne' q).elim
      have pred₀ : leftValue j.A.h (pt j z k) (date a (n+1)) (j.A.h (pt j z k) v) :=
        ⟨v,next.1,fun _ l₀ d₀ => throughout g.regular.right next l₀.le d₀⟩
      rwa [left_unique pred₀ hr]
  have low := lower g.tests start next old (own_guard _ test.2)
  have : date a w+((lowN j.s:ℕ):Time) ≤ date a (n+1) := (add_le_add_left wv _).trans low
  unfold date at this
  have : a+w+lowN j.s ≤ a+(n+1) := by exact_mod_cast this
  omega

/-- A claim which has not announced its death stays for more than 41 upper dwells, unless it is retired. -/
theorem lives (k0 : 0 ≤ k) (kQ : k < j.s.Q) (late : highN j.s ≤ m) (mn : m ≤ n) (soon : n ≤ m+41*highN j.s) (nN : n ≤ N)
    (c : claim j z k (date a m)) (calm : (j.A.F (j.A.h (pt j z k) (date a m))).dying.self = false)
    (quiet : Quiet j z k a m n) : claim j z k (date a n) := by
  suffices all : ∀ i, m ≤ i → i ≤ n → ∀ q, m ≤ q → q ≤ i → claim j z k (date a q) from all n mn le_rfl n mn le_rfl
  intro i mi
  induction i, mi using Nat.le_induction with
  | base => exact fun _ q l h => by rwa [le_antisymm h l]
  | succ i mi ih =>
    intro h
    have past := ih (by omega)
    suffices new : member j.A (pt j z k) (date a (i+1)) by
      have run := W.run (k := k) (m := m) (n := i+1) (by omega) (by omega) (by omega) (by omega) (fun q l e => by
        rcases Nat.lt_or_ge i q with r|r
        · rwa [show q = i+1 by omega]
        · exact (past q l r).1)
      have e := j.stored W.fund run (date_le.mpr (by omega : m ≤ i+1)) le_rfl
      intro q l e'
      rcases Nat.lt_or_ge i q with r|r
      · rw [show q = i+1 by omega]
        exact ⟨new,by rw [e]; exact c.2⟩
      · exact past q l r
    by_contra gone
    have sw := next_date (j := j) (z := z) (k := k) (a := a) (n := i) (fun e => gone (by
      unfold member; rw [e]; exact (past i mi le_rfl).1))
    obtain ⟨u,C⟩ := W.call_of (k := k) (n := i) (by omega) (by omega) (by omega) (by omega) sw (.inl (past i mi le_rfl).1)
    have S := C.spread
    have ui := C.lt
    obtain ⟨M,hM⟩ : ∃ M, M = max m u := ⟨_,rfl⟩
    have same : j.A.h (pt j z k) (date a M) = j.A.h (pt j z k) (date a u) := S.2.2.1 M (by omega) (by omega)
    have here := past M (by omega) (by omega)
    have back : claim j z k (date a u) := by
      unfold claim member Stage.markAt at here ⊢
      rwa [same] at here
    rcases departure (j.physical (atTime j.A.h (date a u)) (pt j z k) _ C.made) back.1 gone with ⟨e,doom⟩|⟨on,due,_⟩
    · exact quiet u (i+1) (by omega) h C gone ⟨back,e,doom⟩
    · have one : j.dieLeft (pt j z k) (date a u) = 1 := final_bill (j := j) (x := pt j z k) (u := date a u) on due
      have one' : j.dieLeft (pt j z k) (date a M) = 1 := by
        rw [←one]; unfold dieLeft; rw [same]
      have run : MemberRun j.A (pt j z k) (date a m) (date a M) :=
        W.run (by omega) (by omega) (by omega) (by omega) fun q x y => (past q x (by omega)).1
      have credit := j.depth_credit run (by
        change _ < date a m+42*((highN j.s:ℕ):Time)
        unfold date
        exact_mod_cast (by omega : a+M < a+m+42*highN j.s))
      have := j.no_announcement (x := pt j z k) (a := date a m) calm
      omega

/-- After a date without a late order at a site no call retires it for L upper dwells. -/
theorem quiet_of {L : ℕ} (width : L+2 < j.s.Q) (no : ¬lateOrder j (pt j z k) (date a m))
    (soon : n ≤ m+L*highN j.s) (nN : n ≤ N) : Quiet j z k a m n := by
  intro u w mw wn c _ r
  have s := c.spread
  have late : lateOrder j (pt j z k) (date a u) := by
    refine ⟨r.1.1,r.2.2,?_⟩
    have := r.2.1.1
    have shape : j.s.U = j.s.stop+4*j.s.Q := rfl
    change (j.A.F (j.A.h (pt j z k) (date a u))).age.val = j.s.U-1 at this
    omega
  rcases le_or_gt u m with q|q
  · have same := s.2.2.1 m q mw
    refine no ?_
    unfold lateOrder member at late ⊢
    rwa [same]
  · have cQ : 0 ≤ k ∧ k < j.s.Q := by
      have := (j.registered r.1.1).2
      rw [show (j.markAt (pt j z k) (date a u)).toCell.addr.val = k from r.1.2] at this
      exact this
    have uw := c.lt
    refine no_order W.fund width (fun v x y => W.tests _ (by omega) (by omega) v ((date_le.mpr (Nat.zero_le _)).trans
      (x.le.trans le_self_add)) (y.trans (date_le.mpr (by omega)))) (date_le.mpr q.le) ?_ no ⟨late,r.2.1.1⟩
    change date a u ≤ date a m+(L:Time)*((highN j.s:ℕ):Time)
    unfold date
    exact_mod_cast (by omega : a+u ≤ a+m+L*highN j.s)

/-- A new claim is a real grant, at the given read. -/
theorem grant_at (k0 : 0 ≤ k) (kQ : k < j.s.Q) (nN : n+1 ≤ N) (old : ¬member j.A (pt j z k) (date a n))
    (new : claim j z k (date a (n+1))) (hc : κ (n+1) k) (r : PhysicalRead j.A (pt j z k) t (date a (n+1))) :
    ∃ dir, Restored j.A (pt j z k) dir t (date a (n+1)) (date a (n+1)) := by
  have sw := next_date (j := j) (z := z) (k := k) (a := a) (n := n) (fun e => old (by
    unfold member; rw [←e]; exact new.1))
  have tn : ¬member j.A (pt j z k) t := by
    intro h
    apply old
    have m := max_lt r.before (date_lt.mpr (Nat.lt_succ_self n) : date a n < date a (n+1))
    unfold member at h ⊢
    rcases le_total t (date a n) with q|q
    · rwa [r.held _ q (date_lt.mpr (Nat.lt_succ_self n))]
    · obtain ⟨i,l,_,b,s⟩ := grid_of (j := j) q r.before.le
      have : i = n := by
        have := date_lt.mp (b.trans_lt r.before)
        omega
      subst this
      rwa [s] at h
  have latent := W.graft k k0 kQ t _ nN r tn new hc
  have m₀ : (atCell j.A ⟨pt j z k,date a (n+1)⟩).kind = .member := new.1
  have y : (atCell j.A ⟨pt j z k,date a (n+1)⟩).kind.live := by rw [m₀]; trivial
  have inactive : ¬(atCell j.A ⟨pt j z k,t⟩).kind.live := by
    change ¬(j.A.F (j.A.h (pt j z k) t)).kind.live
    rw [latent]; decide
  have held : Gap15.holdsUntil j.A (pt j z k) t (date a (n+1)) := fun _ h => r.held _ h.1 h.2
  obtain ⟨dir,g⟩ := ((j.table W.fund).inward r.called held inactive y (Or.inr m₀)).resolve_left (by simp [m₀])
  exact ⟨dir,r.before,r.short,sw,g,le_rfl,fun y h => by rw [le_antisymm h.2 h.1]; exact new.1⟩

/-- A new claim is a real grant. -/
theorem grant (k0 : 0 ≤ k) (kQ : k < j.s.Q) (nN : n+1 ≤ N) (old : ¬member j.A (pt j z k) (date a n))
    (new : claim j z k (date a (n+1))) (hc : κ (n+1) k) :
    ∃ t dir, Restored j.A (pt j z k) dir t (date a (n+1)) (date a (n+1)) ∧ t+j.A.M.P.lower/4 ≤ date a (n+1) ∧
      PhysicalRead j.A (pt j z k) t (date a (n+1)) := by
  have sw := next_date (j := j) (z := z) (k := k) (a := a) (n := n) (fun e => old (by
    unfold member; rw [←e]; exact new.1))
  obtain ⟨t,r,lag⟩ := W.read_of (by omega) (by omega) nN sw (.inr new.1)
  obtain ⟨dir,g⟩ := W.grant_at k0 kQ nN old new hc r
  exact ⟨t,dir,g,lag,r⟩

/-- Every claim has a run with a known beginning. -/
theorem since (k0 : 0 ≤ k) (kQ : k < j.s.Q) (nN : n ≤ N) (c : claim j z k (date a n)) (hc : κ n k) :
    ∃ m ≤ n, Since j (date a 0) (pt j z k) (date a m) (date a n) ∧
      (∀ i, m ≤ i → i ≤ n → claim j z k (date a i)) := by
  obtain ⟨m,mn,all,e⟩ := W.life (by omega) (by omega) nN c
  refine ⟨m,mn,⟨W.run (by omega) (by omega) mn nN fun i l h => (all i l h).1,?_⟩,all⟩
  rcases e with rfl|⟨m',rfl,old⟩
  · exact .inl rfl
  obtain ⟨t,dir,r,_,_⟩ := W.grant k0 kQ (by omega) old (all _ le_rfl mn) ((W.same mn nN all).mpr hc)
  exact .inr ⟨date_le.mpr (Nat.zero_le _),j.fresh_run W.fund (W.front k0 kQ) (date_lt.mpr (Nat.succ_pos _))
    (date_le.mpr (by omega)) r⟩

/-- A contact lasts as long as both claims. -/
theorem contact_lasts (k0 : 0 ≤ k) (kQ : k+1 < j.s.Q) (late : 43*highN j.s ≤ n) (nm : n ≤ m) (mN : m ≤ N)
    (l : ∀ i, n ≤ i → i ≤ m → claim j z k (date a i)) (r : ∀ i, n ≤ i → i ≤ m → claim j z (k+1) (date a i))
    (hc : κ n k) (hit : j.contact (pt j z k) true (date a n)) : j.contact (pt j z k) true (date a m) := by
  have glue {q : ℤ} (q0 : 0 ≤ q) (qQ : q < j.s.Q) (h : ∀ i, n ≤ i → i ≤ m → claim j z q (date a i)) (hq : κ n q) :
      ∃ m' ≤ n, Since j (date a 0) (pt j z q) (date a m') (date a m) := by
    obtain ⟨m',mn,s,all⟩ := W.since q0 qQ (nm.trans mN) (h n le_rfl nm) hq
    refine ⟨m',mn,W.run (by omega) (by omega) (mn.trans nm) mN fun i x y => ?_,s.start⟩
    rcases le_total i n with e|e
    · exact (all i x e).1
    · exact (h i e y).1
  obtain ⟨x,xn,X⟩ := glue k0 (by omega) l hc
  obtain ⟨y,yn,Y⟩ := glue (by omega) kQ r ((W.link (nm.trans mN) ⟨l n le_rfl nm,r n le_rfl nm,hit⟩).mp hc)
  refine link_lasts (dir := true) (w := date a 0) W.fund X (by rwa [near_right]) ?_ (date_le.mpr nm)
    (date_le.mpr xn) (date_le.mpr yn) hit
  change date a 0+43*((highN j.s:ℕ):Time) ≤ _
  unfold date
  exact_mod_cast (by omega : a+0+43*highN j.s ≤ a+n)

/-- A site was dark for two upper dwells before a new claim, so a claim seen twice in this time never went away. -/
theorem steady (k0 : 0 ≤ k) (kQ : k < j.s.Q) (soon : n < m+2*highN j.s) (nN : n ≤ N)
    (l : member j.A (pt j z k) (date a m)) (r : claim j z k (date a n)) (hc : κ n k) {i : ℕ} (mi : m ≤ i) (iN : i ≤ n) :
    claim j z k (date a i) := by
  obtain ⟨m',mn',all,s⟩ := W.life (by omega) (by omega) nN r
  by_cases e : m' ≤ m
  · exact all i (e.trans mi) iN
  exfalso
  rcases s with s|⟨m'',rfl,no⟩
  · omega
  obtain ⟨t,dir,g,_,_⟩ := W.grant k0 kQ (by omega) no (all _ le_rfl mn') ((W.same mn' nN all).mpr hc)
  have fresh := j.fresh_run W.fund (W.front k0 kQ) (date_lt.mpr (Nat.succ_pos _)) (date_le.mpr (by omega)) g
  refine fresh.dim (date a m) ?_ (date_lt.mpr (by omega)) ?_
  · change _ < date a m+2*((highN j.s:ℕ):Time)
    unfold date
    exact_mod_cast (by omega : a+(m''+1) < a+m+2*highN j.s)
  · refine j.ground.letters _ ?_
    rw [show (j.A.F _).kind = .member from l]; trivial

end Tint
end
end Gacs.Paper.SteadyBirth
