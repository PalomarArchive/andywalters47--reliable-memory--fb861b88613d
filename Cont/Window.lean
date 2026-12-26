module

public import Cont.Rear
public import Cont.Bond

/-! A window of a real history over the Q pitches of one claimed base, read on the integer dates a+n. A claim is a member
at its pitch with the right address. Reads are rounded down to the grid of the machine. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}

/-- The lower and upper dwell as numbers, and a quarter of the lower one rounded up. -/
def lowN (s : Level) : ℕ := Eleven.lower s.plan.R s.n
def highN (s : Level) : ℕ := Eleven.upper s.plan.R s.n
def lagN (s : Level) : ℕ := (lowN s+3)/4

theorem low_cast (s : Level) : ((lowN s : ℕ) : Time) = s.low := rfl
theorem high_cast (s : Level) : ((highN s : ℕ) : Time) = s.high := rfl

theorem low_pos (s : Level) : 0 < lowN s := by
  have := (limits s).2.2.1
  rw [←low_cast] at this
  exact_mod_cast this

theorem low_high (s : Level) : lowN s ≤ highN s := by
  have := (limits s).2.2.2.1
  rw [←low_cast,←high_cast] at this
  exact_mod_cast this

theorem ratio (s : Level) : 402*highN s ≤ 403*lowN s := s.plan.lock_cost s.n

theorem lag_pos (s : Level) : 0 < lagN s := by have := low_pos s; unfold lagN; omega
theorem lag_high (s : Level) : lagN s ≤ highN s := by have := low_pos s; have := low_high s; unfold lagN; omega
theorem lag_slack (s : Level) : highN s ≤ lowN s+lagN s := by have := ratio s; unfold lagN; omega

theorem highN_pos (j : Stage p d) : 0 < highN j.s := (low_pos j.s).trans_le (low_high j.s)

/-- The pitch with number k over the base z. -/
def pt (j : Stage p d) (z k : ℤ) : ℤ := z+k*(j.s.B:ℤ)

theorem near_right (j : Stage p d) (z k : ℤ) : Gap15.near j.A (pt j z k) true = pt j z (k+1) := by
  simp only [Gap15.near,Ten.shift,ite_true,pt,show j.A.M.B = j.s.B from rfl]
  ring

theorem near_left (j : Stage p d) (z k : ℤ) : Gap15.near j.A (pt j z k) false = pt j z (k-1) := by
  simp only [Gap15.near,Ten.shift,Bool.false_eq_true,ite_false,pt,show j.A.M.B = j.s.B from rfl]
  ring

/-- A member at pitch k of the base z with exactly this address. -/
def claim (j : Stage p d) (z k : ℤ) (t : Time) : Prop :=
  member j.A (pt j z k) t ∧ (j.markAt (pt j z k) t).addr.val = k

/-- Date number n of a window which starts at a. -/
def date (a n : ℕ) : Time := ((a+n:ℕ):Time)

theorem date_le {a m n : ℕ} : date a m ≤ date a n ↔ m ≤ n := by unfold date; rw [Nat.cast_le]; omega
theorem date_lt {a m n : ℕ} : date a m < date a n ↔ m < n := by unfold date; rw [Nat.cast_lt]; omega
theorem date_add (a m n : ℕ) : date a (m+n) = date a m+(n:Time) := by unfold date; push_cast; ring

/-- At this read the member k of the base z is retired by Finish. This happens on an exit site only (`retires.site`). -/
def retires (j : Stage p d) (z k : ℤ) (u : Time) : Prop :=
  claim j z k u ∧ Control.ending (j.readControl (pt j z k) u) ∧ (j.A.F (j.A.h (pt j z k) u)).doomed = true

theorem retires.site {j : Stage p d} {z k : ℤ} {u : Time} (r : retires j z k u) : Control.midway j.s k := by
  have h := Control.ending.near r.2.1 r.1.1 r.2.2
  have e : ((Control.cells (j.readControl (pt j z k) u)).center.addr.val : ℤ) = k := r.1.2
  rwa [e] at h

/-- The two exit sites of a row. In a short row they are the same. -/
def exitSite (j : Stage p d) (b : Bool) : ℤ := if b = true ∨ j.s.Q < 1000 then center j.s else center j.s+400

theorem exit_site {j : Stage p d} {k : ℤ} (h : Control.midway j.s k) : ∃ b, k = exitSite j b := by
  rcases h with h|⟨wide,h⟩
  · exact ⟨true,by rw [exitSite,ite_eq_left (.inl rfl)]; exact h⟩
  · exact ⟨false,by rw [exitSite,ite_eq_right (by simp only [Bool.false_eq_true,false_or]; omega)]; exact h⟩

theorem exit_span {j : Stage p d} (size : 1000 ≤ j.s.Q) (b : Bool) : 0 ≤ exitSite j b ∧ exitSite j b < j.s.Q ∧
    center j.s ≤ exitSite j b ∧ exitSite j b ≤ center j.s+400 := by
  unfold exitSite center
  split <;> omega

/-- The conditions of the window. The last two are the ones a dry stretch must supply. -/
structure Window (j : Stage p d) (z : ℤ) (a N : ℕ) : Prop where
  fund : funded j.s
  warm : 6*highN j.s ≤ a
  tests : ∀ k : ℤ, -2 ≤ k → k ≤ j.s.Q+1 → ∀ v : Time, date a 0 ≤ v+4*j.s.high → v ≤ date a N →
    tested j.A ⟨pt j z k,v⟩ ∧ guard j.A.M j.A.h (pt j z k) v true
  /-- No other kind turns into a member of this base. -/
  graft : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → ∀ u w : Time, date a 0 ≤ w → w ≤ date a N → PhysicalRead j.A (pt j z k) u w →
    ¬member j.A (pt j z k) u → claim j z k w → (j.A.F (j.A.h (pt j z k) u)).kind = .latent
  /-- No member of this base meets a partner of another kind on an inner side. -/
  pure : ∀ (k : ℤ) (dir : Bool) (t : Time), date a 0 ≤ t → t ≤ date a N → claim j z k t →
    ¬endCell dir (j.A.F (j.A.h (pt j z k) t)).toHead → j.contact (pt j z k) dir t →
    member j.A (Gap15.near j.A (pt j z k) dir) t

variable {j : Stage p d} {z k : ℤ} {a N n m u w : ℕ} {t v : Time}

/-- The state is constant between grid dates. -/
theorem floor_state (x : ℤ) (t : Time) : j.A.h x t = j.A.h x ((⌊t⌋₊:ℕ):Time) := j.gridline x t

theorem next_date (h : j.A.h (pt j z k) (date a (n+1)) ≠ j.A.h (pt j z k) (date a n)) :
    switch j.A.h (pt j z k) (date a (n+1)) := by
  obtain ⟨v,l,e,s⟩ := change_between j.ground.regular.right (date_le.mpr (Nat.le_succ n)) h
  obtain ⟨m,rfl⟩ := switches_integer j.gridline s
  have : m = a+(n+1) := by
    unfold date at l e
    rw [Nat.cast_lt] at l
    rw [Nat.cast_le] at e
    omega
  subst m
  exact s

/-- A switch which starts or ends a member has a real read. -/
theorem read_of (W : Window j z a N) (k0 : -2 ≤ k) (kQ : k ≤ j.s.Q+1) (nN : n+1 ≤ N)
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

/-- A read may be moved down to the grid. -/
theorem PhysicalRead.floor {x : ℤ} {c : ℕ} (r : PhysicalRead j.A x t (c:Time)) (lag : t+j.A.M.P.lower/4 ≤ (c:Time)) :
    Gap15.producedAt j.A x ((⌊t⌋₊:ℕ):Time) (c:Time) ∧ ⌊t⌋₊+lagN j.s ≤ c ∧ c ≤ ⌊t⌋₊+highN j.s ∧
      (∀ m : ℕ, ⌊t⌋₊ ≤ m → m < c → j.A.h x (m:Time) = j.A.h x ((⌊t⌋₊:ℕ):Time)) ∧
      ∀ m : ℕ, ⌊t⌋₊ < m → m < c → ¬switch j.A.h x (m:Time) := by
  have row : atTime j.A.h t = atTime j.A.h ((⌊t⌋₊:ℕ):Time) := funext fun y => floor_state y t
  refine ⟨?_,?_,?_,fun m l h => ?_,fun m l h => r.stable _ ((Nat.floor_lt zero_le).mp l) (by exact_mod_cast h)⟩
  · have c := r.called
    unfold Gap15.producedAt at c ⊢
    rwa [←row]
  · have le : ((⌊t⌋₊:ℕ):Time)+(lowN j.s:Time)/4 ≤ (c:Time) :=
      (add_le_add_left (Nat.floor_le zero_le) _).trans lag
    have e : 4*⌊t⌋₊+lowN j.s ≤ 4*c := by
      have : 4*((⌊t⌋₊:ℕ):Time)+(lowN j.s:Time) ≤ 4*(c:Time) := by
        have := mul_le_mul_of_nonneg_left le (zero_le : (0:Time) ≤ 4)
        rwa [mul_add,mul_div_cancel₀ _ (by norm_num : (4:Time) ≠ 0)] at this
      exact_mod_cast this
    unfold lagN
    omega
  · have s : (c:Time) < t+(highN j.s:Time) := r.short
    have : (c:Time) < ((⌊t⌋₊+1+highN j.s:ℕ):Time) := by
      push_cast
      exact s.trans (add_lt_add_left (Nat.lt_floor_add_one t) _)
    have := Nat.cast_lt.mp this
    omega
  · rw [←floor_state x t]
    rcases l.eq_or_lt with e|e
    · rw [←e,←floor_state]
    · exact r.held _ ((Nat.floor_lt zero_le).mp e).le (by exact_mod_cast h)

end
end Gacs.Paper.SteadyBirth
