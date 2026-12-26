module

public import Cont.Arms

/-! **A cell is lost only after a full Die timer.** `Site.fate`: if a live cell which is not at its terminal cut is no longer live at
the next date, then in each stretch of two upper dwells within the last 262 lower dwells there was a read at which it was charged. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {a N n m c q : ℕ}

/-- The cell at x is live. -/
def aliveAt (j : Stage p d) (x : ℤ) (t : Time) : Prop := (j.data x t).kind.live

/-- The calls left on the Die timer. -/
def lifeLeft (j : Stage p d) (x : ℤ) (t : Time) : ℕ := Fourteen.left (j.data x t).death

namespace Site
variable (S : Site j x a N)
include S

theorem runs (nN : n ≤ N) (all : ∀ i, m ≤ i → i ≤ n → aliveAt j x (date a i)) :
    Fourteen.IntervalChecks j.A.M j.A.h x (date a m) (date a n) := by
  have g := j.ground
  refine ⟨g.tests,g.regular.right,g.regular.finite,fun b l h => ?_,fun b l h => ?_⟩
  · obtain ⟨i,q,e,_,s⟩ := grid_of (j := j) l h
    rw [s]
    exact (g.letters _ (all i q e)).1
  · exact (S.tests x (.inl rfl) b ((date_le.mpr (Nat.zero_le _)).trans (l.trans le_self_add))
      (h.trans (date_le.mpr nN))).2

/-- The timer loses at most one call at each change, and changes are a lower dwell apart. -/
theorem credit (mn : m ≤ n) (nN : n ≤ N) (all : ∀ i, m ≤ i → i ≤ n → aliveAt j x (date a i)) :
    ∃ K, lifeLeft j x (date a m) ≤ lifeLeft j x (date a n)+K ∧
      (K = 0 ∨ ∃ c, m < c ∧ c ≤ n ∧ switch j.A.h x (date a c) ∧ m+1+(K-1)*lowN j.s ≤ c) := by
  induction n, mn using Nat.le_induction with
  | base => exact ⟨0,le_rfl,.inl rfl⟩
  | succ n mn ih =>
    obtain ⟨K,le,h⟩ := ih (by omega) fun i x y => all i x (by omega)
    by_cases st : j.A.h x (date a (n+1)) = j.A.h x (date a n)
    · have e : j.data x (date a (n+1)) = j.data x (date a n) := congrArg (fun z => (j.cell z).2) st
      refine ⟨K,by unfold lifeLeft at le ⊢; rwa [e],h.imp id fun ⟨c,x,y,z⟩ => ⟨c,x,by omega,z⟩⟩
    have old := all n mn (by omega)
    have new := all (n+1) (by omega) le_rfl
    obtain ⟨u,r,same⟩ := S.follows nN st new
    have f := j.physical (atTime j.A.h u) x _ r.called
    have e : j.data x (date a n) = (j.readControl x u).center.2 := congrArg (fun z => (j.cell z).2) same.symm
    have sp : lifeLeft j x (date a n) ≤ lifeLeft j x (date a (n+1))+1 := by
      unfold lifeLeft
      rw [e]
      exact spend_death f (by have := old; unfold aliveAt at this; rw [e] at this; exact this) new
    refine ⟨K+1,by omega,.inr ⟨n+1,by omega,le_rfl,step_switch st,?_⟩⟩
    rcases h with rfl|⟨c,mc,cn,sw,far⟩
    · simp; omega
    · have := S.spaced nN cn sw (step_switch st) old
      rcases Nat.eq_zero_or_pos K with rfl|K1
      · simp; omega
      · obtain ⟨k,rfl⟩ : ∃ k, K = k+1 := ⟨K-1,by omega⟩
        simp only [Nat.add_sub_cancel] at far ⊢
        rw [Nat.add_mul,Nat.one_mul]
        omega

/-- The read of the call at which the cell is lost. -/
theorem last_read (nN : n+1 ≤ N) (old : aliveAt j x (date a n)) (lost : ¬aliveAt j x (date a (n+1))) :
    ∃ u, PhysicalRead j.A x u (date a (n+1)) ∧ j.A.h x u = j.A.h x (date a n) := by
  have ch : j.A.h x (date a (n+1)) ≠ j.A.h x (date a n) := fun e => lost (by
    have e' : j.data x (date a (n+1)) = j.data x (date a n) := congrArg (fun z => (j.cell z).2) e
    unfold aliveAt; rw [e']; exact old)
  have g := j.ground
  have pos : (0:Time) < date a (n+1) := by unfold date; exact_mod_cast Nat.succ_pos _
  obtain ⟨w,start,next,_⟩ := prior g.regular.finite pos (step_switch ch)
  have test := S.tests x (.inl rfl) (date a (n+1)) ((date_le.mpr (Nat.zero_le _)).trans le_self_add) (date_le.mpr nN)
  have wn : w ≤ date a n := by
    obtain ⟨m,rfl⟩ := switches_integer j.gridline start
    have := next.1
    unfold date at this ⊢
    rw [Nat.cast_lt] at this
    rw [Nat.cast_le]
    omega
  have eqn : j.A.h x (date a n) = j.A.h x w :=
    throughout g.regular.right next wn (date_lt.mpr (Nat.lt_succ_self n))
  have occ : j.A.M.L.present (j.A.h x w) := by
    have l : (j.A.F (j.A.h x (date a n))).kind.live := old
    rw [eqn] at l
    exact (g.letters _ l).1
  obtain ⟨u,wu,lag,short,eq,call⟩ := observation g.tests g.regular.right g.regular.finite start next occ test.2
  have ub := (lt_add_of_pos_right u (div_pos j.A.M.P.pos (by norm_num) : 0 < j.A.M.P.lower/4)).trans_le lag
  exact ⟨u,⟨ub,short,call,fun _ d z => (throughout g.regular.right next (wu.le.trans d) z).trans eq.symm,
    fun _ p z q => z.not_ge (next.2.2 _ (wu.trans p) q)⟩,eq.trans eqn.symm⟩

/-- Two upper dwells without a charged read leave the timer full. -/
theorem refreshed (mn : m+2*highN j.s ≤ n) (nN : n ≤ N) (all : ∀ i, m ≤ i → i ≤ n → aliveAt j x (date a i))
    (calm : ∀ u, date a m ≤ u → u ≤ date a n → ¬Control.charged (j.readControl x u)) :
    (j.data x (date a n)).death = Fourteen.fresh p₁ := by
  have run := S.runs nN all
  have lives : ∀ t, date a m ≤ t → t ≤ date a n → aliveAt j x t := fun t l h => by
    obtain ⟨i,q,e,_,s⟩ := grid_of (j := j) l h
    have e' : j.data x t = j.data x (date a i) := congrArg (fun z => (j.cell z).2) (s x)
    unfold aliveAt
    rw [e']
    exact all i q e
  let work (z : j.L.S) : ℕ := if (j.cell z).2.kind.live ∧ (j.cell z).2.death ≠ Fourteen.fresh p₁ then 1 else 0
  have done : work (j.h x (date a n)) = 0 := by
    refine Fourteen.ready run (work := work) (N := 1) (fun z => by simp only [work]; split <;> omega) ?_ ?_
    · intro t z l r action
      have f : Control.Follows (j.readControl x t) (j.cell z).2 := j.physical _ _ _ action
      left
      simp only [work]
      refine ite_eq_right fun ⟨lv,no⟩ => no ?_
      have k := (f.survivor (lives t l r) lv).1
      unfold Control.timerOut at k
      rw [ite_eq_right (calm t l r)] at k
      exact (Option.some.inj k).symm
    · change date a m+tau 1 ((highN j.s:ℕ):Time) ≤ date a n
      unfold tau date
      exact_mod_cast (by omega : a+m+(1+1)*highN j.s ≤ a+n)
  by_contra no
  have one : work (j.h x (date a n)) = 1 := ite_eq_left ⟨all n (by omega) le_rfl,no⟩
  omega

/-- **The fate of a cell.** If a live cell away from its terminal cut is lost at date n+1, then each stretch of two upper dwells
which starts less than 262 lower dwells before the end contains a date at which a read of it is charged. -/
theorem fate (nN : n+1 ≤ N) (all : ∀ i, m ≤ i → i ≤ n → aliveAt j x (date a i))
    (lost : ¬aliveAt j x (date a (n+1)))
    (open₀ : ∀ u, j.A.h x u = j.A.h x (date a n) → ¬Gap15.terminal (Control.actor (j.readControl x u).center))
    (mq : m ≤ q) (qn : q+2*highN j.s ≤ n) (near : n < q+2*highN j.s+262*lowN j.s) :
    ∃ u, date a q ≤ u ∧ u ≤ date a (q+2*highN j.s) ∧ Control.charged (j.readControl x u) := by
  by_contra none
  push Not at none
  have full := S.refreshed (m := q) (n := q+2*highN j.s) le_rfl (by omega) (fun i x y => all i (by omega) (by omega)) none
  obtain ⟨K,le,h⟩ := S.credit (m := q+2*highN j.s) qn (by omega) (fun i x y => all i (by omega) y)
  have old := all n (by omega) le_rfl
  obtain ⟨u,r,same⟩ := S.last_read nN old lost
  have f := j.physical (atTime j.A.h u) x _ r.called
  have e : j.data x (date a n) = (j.readControl x u).center.2 := congrArg (fun z => (j.cell z).2) same.symm
  have due := (f.loss (by have := old; unfold aliveAt at this; rw [e] at this; exact this) lost).resolve_left (open₀ u same)
  rw [←e] at due
  have one : lifeLeft j x (date a n) = 1 := (Fourteen.last _ (by decide : 0 < p₁)).1.mp due
  have top : lifeLeft j x (date a (q+2*highN j.s)) = 264 := by
    unfold lifeLeft
    rw [full]
    rfl
  rcases h with rfl|⟨c,_,cn,_,far⟩
  · omega
  · have := Nat.mul_le_mul_right (lowN j.s) (show 262 ≤ K-1 by omega)
    omega

end Site
end
end Gacs.Paper.SteadyBirth
