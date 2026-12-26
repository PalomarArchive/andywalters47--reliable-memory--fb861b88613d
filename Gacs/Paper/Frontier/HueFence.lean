module

public import Gacs.Paper.Frontier.HueFront

/-! §21.12. Two standing cells of the message color close the stretch between them. A wrong color has its source exactly one body
away, under any version of the germ rule. So a stretch can only be entered when one of its two end cells is lost.
`Guarded` is what remains: a finite relay of end cells which gives up at most the padding. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
open Control
open Ten (Input)
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
noncomputable section
open Seventeen.Locus Gap15 Cradle Cradle.Glass Ribbon
open Stage Cradle.Splice Ridge
open FirstHue (byStart)
variable {g : Goal} (R : Gacs.Paper.Frontier.Rise (Assembly.receiver.design g) g.val)

/-- The cell a stands with the message color from t to u. -/
def Stands (a : ℤ) (t u : Time) : Prop :=
  ∀ v ∈ Set.Icc t u, (lower R).present a v ∧ (lower R).hue ((lower R).h a v) = R.m.msg 0

/-- Every cell seen in [a,b] up to t had the message color. -/
def Pure (a b : ℤ) (t : Time) : Prop :=
  ∀ z ∈ Set.Icc a b, ∀ v ≤ t, (lower R).present z v → (lower R).hue ((lower R).h z v) = R.m.msg 0

variable {R} {l h a b z : ℤ} {t u : Time}

/-- `covered` on the wide window. -/
theorem coveredWide {p : Design} {δ : ℝ} (R : Gacs.Paper.Frontier.Rise p δ) (init : (lower R).startBirth)
    {l h y : ℤ} {t : Time} (strip : StartStrip R l h) (near : |y-R.x| ≤ 5370*Lift21.big p.plan R.n)
    (off : y+(B p.plan.R R.n:ℤ) ≤ l ∨ h ≤ y)
    (after : (SelfOrg.start p.plan R.n:Time) ≤ t) (date : byStart R t) :
    ∃ z, |z-y| < 3*(B p.plan.R R.n:ℤ) ∧ (lower R).present z t := by
  have wide : 23*B p.plan.R R.n ≤ B p.plan.R (R.n+1) := (Eleven.step p.plan.large R.n).bigW
  have pos : 0 < B p.plan.R R.n := (scales_pos p.plan.large R.n).1
  have near' := near
  unfold Lift21.big at near'
  rw [abs_le] at near'
  have blue := strip y (by
    change R.x-Lift21.guard*(B p.plan.R (R.n+1):ℤ) ≤ y
    norm_num [Lift21.guard,C₂,Twelve.span₀]
    omega) (by
    change y+(B p.plan.R R.n:ℤ) ≤ R.x+(Lift21.guard+2:ℤ)*B p.plan.R (R.n+1)
    norm_num [Lift21.guard,C₂,Twelve.span₀]
    omega) off
  have safe : SelfOrg.safe (lower R).w (lower R).n y (SelfOrg.start p.plan R.n) t
      (9*B p.plan.R (lower R).n) := by
    intro z dist v high _
    change |z-y| ≤ 9*(B p.plan.R R.n:ℤ) at dist
    rw [abs_le] at dist
    have long : Eleven.upper p.plan.R R.n ≤ Eleven.upper p.plan.R (R.n+1) :=
      Nat.le_mul_of_pos_right _ (by have := large_factors p.plan.large R.n; omega)
    apply R.localInput.clean z _ _ v _ _
    · change R.x-Lift21.guard*(B p.plan.R (R.n+1):ℤ) ≤ z
      norm_num [Lift21.guard,C₂,Twelve.span₀]
      omega
    · change z < R.x+(Lift21.guard+2:ℤ)*B p.plan.R (R.n+1)
      norm_num [Lift21.guard,C₂,Twelve.span₀]
      omega
    · simp only [Lift21.endDate,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      exact high.trans (add_le_add date (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr long) zero_le))
    exact (show (Lift21.endDate p.plan R.n:Time) <
      Lift21.Ysize p.plan R.n*(Eleven.upper p.plan.R R.n:Time) by
        exact_mod_cast Time19.Chase.paidToZero p.plan R.n).trans_le le_add_self
  have stays := SelfOrg.persistent (lower R).w (lower R).n p.orbit (lower R).ok.1
    (replenished (lower R) init) after safe (controlled _ _ _ _ blue.1)
  obtain ⟨z,d,close,seen⟩ := stays.1
  exact ⟨z,close,((lower R).display.mp seen).1⟩

theorem fence (init : (lower R).startBirth) (strip : StartStrip R l h)
    (left : |a-R.x| ≤ 5370*Lift21.big (Assembly.receiver.design g).plan R.n)
    (right : |b-R.x| ≤ 5370*Lift21.big (Assembly.receiver.design g).plan R.n)
    (off : b+(B (Assembly.receiver.design g).plan.R R.n:ℤ) ≤ l ∨ h ≤ a)
    (after : (SelfOrg.start (Assembly.receiver.design g).plan R.n:Time) ≤ t) (date : byStart R u)
    (A : Stands R a t u) (C : Stands R b t u) (old : Pure R a b t) : Pure R a b u := by
  intro z at' v vu on
  rcases le_total v t with past|late
  · exact old z at' v past on
  by_contra wrong
  obtain ⟨y,inn,w,tw,wv,⟨here,bad⟩,least⟩ :=
    first_bad (lower R).ground.regular.right (Set.finite_Icc a b)
      (fun _ s => (lower R).M.L.present s ∧ (lower R).hue s ≠ R.m.msg 0)
      at' late (fun z hz q => q.2 (old z hz _ le_rfl q.1)) ⟨on,wrong⟩
  have past : ∀ z ∈ Set.Icc a b, ∀ v < w, (lower R).present z v →
      (lower R).hue ((lower R).h z v) = R.m.msg 0 := by
    intro z hz q early live
    rcases le_total q t with p|since
    · exact old z hz q p live
    by_contra no
    exact least z hz q since early ⟨live,no⟩
  have wu := wv.trans vu
  have wdate : byStart R w := wu.trans date
  have low := A w ⟨tw.le,wu⟩
  have top := C w ⟨tw.le,wu⟩
  have pos : (0:ℤ) < (lower R).M.B := by exact_mod_cast (lower R).M.width
  have ya : y ≠ a := fun e => bad (by subst e;exact low.2)
  have yb : y ≠ b := fun e => bad (by subst e;exact top.2)
  have legal := (lower R).ground.regular.legal w
  have lo : a+(lower R).M.B ≤ y := by
    by_contra! c
    exact (legal a y low.1 here (lt_of_le_of_ne inn.1 (Ne.symm ya))).not_gt c
  have hi : y+(lower R).M.B ≤ b := by
    by_contra! c
    exact (legal y b here top.1 (lt_of_le_of_ne inn.2 yb)).not_gt c
  have next (j : Bool) : Ten.shift y j (lower R).M.B ∈ Set.Icc a b := by
    cases j <;> simp only [Ten.shift] <;> constructor <;> simp <;> omega
  have near : |y-R.x| ≤ 5370*Lift21.big (Assembly.receiver.design g).plan R.n := by
    rw [abs_le] at left right ⊢
    omega
  have guard := strip_guard R (near.trans (by
    have : 0 ≤ (Lift21.big (Assembly.receiver.design g).plan R.n:ℤ) := by positivity
    omega)) wdate w le_rfl
  have afterW := after.trans_lt tw
  rcases first_source (lower R) guard (start_dated (lower R) afterW) (zero_le.trans_lt afterW)
      here bad (fun v vu on => past y inn v vu on) with
    ⟨j,v,vu,_,_,there,ink⟩ | ⟨born,⟨j,_,v,vu,all⟩ | alone⟩
  · exact ink (past _ (next j) v vu there)
  · obtain ⟨there,_,_,ink⟩ := all v le_rfl vu
    exact ink (past _ (next j) v vu there)
  obtain ⟨r,ru,alone⟩ := alone
  obtain ⟨q,qlow,qw⟩ := exists_between (max_lt ru afterW)
  obtain ⟨x,close,onx⟩ := coveredWide R init strip near (by
    change b+((lower R).M.B:ℤ) ≤ l ∨ h ≤ a at off
    change y+((lower R).M.B:ℤ) ≤ l ∨ h ≤ y
    omega) ((le_max_right _ _).trans qlow.le) (qw.le.trans wdate)
  have cut := alone q ((le_max_left _ _).trans_lt qlow) qw x onx
  change |x-y| < 3*((lower R).M.B:ℤ) at close
  rw [abs_lt] at close
  have one : max x (y-2*((lower R).M.B:ℤ)) ∈
      Set.Ico (y-2*((lower R).M.B:ℤ)) (y+3*((lower R).M.B:ℤ)) := ⟨by omega,by omega⟩
  have two : max x (y-2*((lower R).M.B:ℤ)) ∈ Set.Ico x (x+((lower R).M.B:ℤ)) := ⟨by omega,by omega⟩
  exact Set.disjoint_left.mp cut one two

variable (R) in
/-- A relay of end cells from `start n` to u which still closes [lo,hi] at the end. Each pair stands over its own interval. -/
def Relay (l h lo hi : ℤ) (u : Time) : Prop :=
  ∃ (N : ℕ) (a b : ℕ → ℤ) (d : ℕ → Time),
    d 0 = SelfOrg.start (Assembly.receiver.design g).plan R.n ∧ d (N+1) = u ∧
    (∀ k ≤ N, d k ≤ d (k+1) ∧ Stands R (a k) (d k) (d (k+1)) ∧ Stands R (b k) (d k) (d (k+1))) ∧
    (∀ k < N, a k ≤ a (k+1) ∧ b (k+1) ≤ b k) ∧
    a N ≤ lo ∧ hi ≤ b N ∧
    (∀ k ≤ N, |a k-R.x| ≤ 5370*Lift21.big (Assembly.receiver.design g).plan R.n ∧
      |b k-R.x| ≤ 5370*Lift21.big (Assembly.receiver.design g).plan R.n ∧
      (b k+(B (Assembly.receiver.design g).plan.R R.n:ℤ) ≤ l ∨ h ≤ a k))

theorem relayPure {lo hi : ℤ} (big : 2*SelfOrg.cost ≤ (Assembly.receiver.design g).plan.R)
    (init : (lower R).startBirth) (strip : StartStrip R l h) (date : byStart R u)
    (relay : Relay R l h lo hi u) : Pure R lo hi u := by
  obtain ⟨N,a,b,d,first,last,stand,shrink,le,ge,site⟩ := relay
  have dates : ∀ k ≤ N+1, d 0 ≤ d k := by
    intro k
    induction k with
    | zero => exact fun _ => le_rfl
    | succ k ih => exact fun few => (ih (by omega)).trans (stand k (by omega)).1
  have ends : ∀ m k, k+m = N+1 → d k ≤ u := by
    intro m
    induction m with
    | zero => intro k e; rw [←last,show k = N+1 by omega]
    | succ m ih => exact fun k e => (stand k (by omega)).1.trans (ih (k+1) (by omega))
  have run : ∀ k ≤ N, Pure R (a k) (b k) (d (k+1)) := by
    intro k
    induction k with
    | zero =>
      intro few
      refine fence init strip (site 0 few).1 (site 0 few).2.1 (site 0 few).2.2 first.ge
        ((ends N 1 (by omega)).trans date) (stand 0 few).2.1 (stand 0 few).2.2 ?_
      intro z at' v past on
      refine pastFar R big init strip z ?_ v (past.trans first.le) on ?_
      · have := (site 0 few).1
        have := (site 0 few).2.1
        rw [abs_le] at *
        have := at'.1
        have := at'.2
        omega
      have := at'.1
      have := at'.2
      rcases (site 0 few).2.2 with e|e
      · left
        change z+(B (Assembly.receiver.design g).plan.R R.n:ℤ) ≤ l
        omega
      exact .inr (by omega)
    | succ k ih =>
      intro few
      refine fence init strip (site _ few).1 (site _ few).2.1 (site _ few).2.2
        (first.ge.trans (dates _ (by omega))) ((ends (N-(k+1)) (k+1+1) (by omega)).trans date)
        (stand _ few).2.1 (stand _ few).2.2 ?_
      intro z at' v past on
      have tight := shrink k (by omega)
      exact ih (by omega) z ⟨tight.1.trans at'.1,at'.2.trans tight.2⟩ v past on
  intro z at' v vu on
  exact run N le_rfl z ⟨le.trans at'.1,at'.2.trans ge⟩ v (vu.trans last.ge) on

variable (R) in
/-- What remains. Up to u no wrong arm or member stands within Y. Then on both sides of the hole a relay of standing cells
closes everything beyond the padding. -/
def GuardedAt (P : ℤ) : Prop :=
  ∀ l h : ℤ, l ≤ h → h-l ≤ 7*Lift21.span (Assembly.receiver.design g).plan R.n →
    3*(h-l) < Lift21.big (Assembly.receiver.design g).plan R.n → StartStrip R l h →
    ∀ Y : ℤ, 246*Lift21.big (Assembly.receiver.design g).plan R.n ≤ Y →
      Y ≤ 5340*Lift21.big (Assembly.receiver.design g).plan R.n →
    ∀ u : Time, (SelfOrg.start (Assembly.receiver.design g).plan R.n:Time) < u → byStart R u →
      (∀ y, |y-R.x| ≤ Y → ∀ v ≤ u, ¬Wrong R y v) →
      (max (h+P) (R.x-Y+P) ≤ R.x+Y-P → Relay R l h (max (h+P) (R.x-Y+P)) (R.x+Y-P) u) ∧
      (R.x-Y+P ≤ min (l-P) (R.x+Y-P) → Relay R l h (R.x-Y+P) (min (l-P) (R.x+Y-P)) u)

variable (R) in
def Guarded : Prop :=
  ∃ P : ℤ, (B (Assembly.receiver.design g).plan.R R.n:ℤ) ≤ P ∧
    4*P ≤ Lift21.big (Assembly.receiver.design g).plan R.n ∧ GuardedAt R P

theorem border_of_guarded (big : 2*SelfOrg.cost ≤ (Assembly.receiver.design g).plan.R)
    (init : (lower R).startBirth) (guarded : Guarded R) : Border R := by
  obtain ⟨P,one,slim,guarded⟩ := guarded
  refine ⟨P,one,slim,?_⟩
  intro l h le width small strip Y low top u after date clear z near off on
  obtain ⟨right,left⟩ := guarded l h le width small strip Y low top u after date clear
  have k := abs_le.mp (le_refl |z-R.x|)
  rcases off with side|side
  · exact relayPure big init strip date (left (by rw [le_min_iff];omega)) z
      ⟨by omega,by rw [le_min_iff];omega⟩ u le_rfl on
  exact relayPure big init strip date (right (by rw [max_le_iff];omega)) z
    ⟨by rw [max_le_iff];omega,by omega⟩ u le_rfl on

#print axioms border_of_guarded
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
