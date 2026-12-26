module

public import Cut22.CutBirth
public import Cut22.Rear
public import Cut22.Bond
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! A window of a real history over the Q pitches of one claimed base, read on the integer dates a+n. A claim is a member
at its pitch with the right address. Reads are rounded down to the grid of the machine. -/

@[expose] public section

namespace Gacs.Paper.Contested
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}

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
theorem read_of {anchor : ℤ} (W : Window j z a N anchor) (zone : anchor-310 ≤ k ∧ k ≤ anchor+310) (k0 : -2 ≤ k) (kQ : k ≤ j.s.Q+1) (nN : n+1 ≤ N)
    (sw : switch j.A.h (pt j z k) (date a (n+1)))
    (live : member j.A (pt j z k) (date a n) ∨ member j.A (pt j z k) (date a (n+1))) :
    ∃ u : Time, PhysicalRead j.A (pt j z k) u (date a (n+1)) ∧ u+j.A.M.P.lower/4 ≤ date a (n+1) := by
  have g := j.ground
  have pos : (0:Time) < date a (n+1) := by unfold date; exact_mod_cast Nat.succ_pos _
  obtain ⟨w,start,next,_⟩ := prior g.regular.finite pos sw
  have test := W.tests k (by rw [abs_le]; omega) k0 kQ (date a (n+1)) ((date_le.mpr (Nat.zero_le _)).trans le_self_add) (date_le.mpr nN)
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
end Gacs.Paper.Contested
