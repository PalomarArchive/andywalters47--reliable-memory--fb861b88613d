module

public import Cont.Fill

/-! **All conversions to one base lie in one short interval**, and before it the row has no claim. So only the retirement
of the central member is left as a condition of a window of a clean row. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m : ℕ} {t v : Time}

/-- At this date some arm which is aimed at the base z stands at the last age. -/
def hot (j : Stage p d) (z : ℤ) (a n : ℕ) : Prop :=
  ∃ k : ℤ, 0 ≤ k ∧ k < j.s.Q ∧ aimed j z k (date a n) ∧ ageOf j (pt j z k) (date a n) = j.s.U-1

/-- Length of the interval of conversions. -/
def burst (j : Stage p d) : ℕ := 533*(j.s.Q*highN j.s)+267*highN j.s

/-- Length of a strip for which the statements hold. -/
def reachN (j : Stage p d) : ℕ := 1300000000000*(j.s.Q*highN j.s)

theorem not_claim (on : aimed j z k t) : ¬claim j z k t := fun c => on.1.2 c.1

theorem Rowsites.cluster (R : Rowsites j z a N) (short : N ≤ reachN j) (mN : m ≤ N) (h : hot j z a n) (h' : hot j z a m) :
    m ≤ n+burst j := by
  by_contra! far
  obtain ⟨k,k0,kQ,on,last⟩ := h
  obtain ⟨l,l0,lQ,on',last'⟩ := h'
  unfold burst at far
  have all (i : ℕ) (x : i ≤ n+267*highN j.s) : aimed j z k (date a i) :=
    R.full short mN on' (by omega) l0 lQ k0 kQ (by omega)
  exact burnt (R k k0 kQ) (m := n) (n := n+267*highN j.s) le_rfl (by omega) (fun i _ x => (all i x).1) last

theorem Rowsites.before (R : Rowsites j z a N) (short : N ≤ reachN j) (nN : n ≤ N) (h : hot j z a n)
    (mn : m+burst j ≤ n) (k : ℤ) : ¬claim j z k (date a m) := by
  intro c
  obtain ⟨l,l0,lQ,on,last⟩ := h
  unfold burst at mn
  have r := claim_range c
  exact not_claim (R.full short nN on (by omega) l0 lQ r.1 r.2 (by omega)) c

/-- Without a hot date the row is cold. -/
theorem cold_of (no : ∀ n ≤ N, ¬hot j z a n) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (l : date a 0 ≤ t) (h : t ≤ date a N) :
    cold j z k t := by
  intro on
  obtain ⟨i,_,iN,_,s⟩ := grid_of (j := j) l h
  have lt : (j.A.F (j.A.h (pt j z k) t)).age.val < j.s.U := (j.data (pt j z k) t).repair.age.isLt
  have ne : (j.A.F (j.A.h (pt j z k) t)).age.val ≠ j.s.U-1 := fun e => no i iN ⟨k,k0,kQ,by
    unfold aimed arm rawAt atCell at on ⊢
    rw [s] at on; exact on,by
    rw [s] at e; exact e⟩
  omega

/-- Clean pitches around a row. -/
structure Clean (j : Stage p d) (z : ℤ) (a N : ℕ) : Prop where
  fund : funded j.s
  warm : 6*highN j.s ≤ a
  tests : ∀ k : ℤ, -2 ≤ k → k ≤ j.s.Q+1 → ∀ v : Time, date a 0 ≤ v+4*j.s.high → v ≤ date a N →
    tested j.A ⟨pt j z k,v⟩ ∧ guard j.A.M j.A.h (pt j z k) v true

theorem Clean.rowsites (C : Clean j z a N) : Rowsites j z a N := fun k k0 kQ => by
  refine ⟨C.fund,C.warm,fun y hy v l h => ?_⟩
  rcases hy with rfl|⟨i,rfl⟩
  · exact C.tests k (by omega) (by omega) v l h
  cases i
  · rw [near_left]; exact C.tests _ (by omega) (by omega) v l h
  · rw [near_right]; exact C.tests _ (by omega) (by omega) v l h

/-- Dates m to m+n of a strip as a strip. -/
theorem date_shift (a m i : ℕ) : date (a+m) i = date a (m+i) := by unfold date; rw [Nat.add_assoc]

theorem Clean.part (C : Clean j z a N) (mn : m+n ≤ N) : Clean j z (a+m) n := by
  refine ⟨C.fund,by have := C.warm; omega,fun k x y v l h => C.tests k x y v (le_trans ?_ l) (h.trans ?_)⟩
  · rw [date_shift]; exact date_le.mpr (by omega)
  · rw [date_shift]; exact date_le.mpr mn

/-- **A part of a clean strip without conversions is a dry row.** -/
theorem Clean.dry (C : Clean j z a N) (m1 : highN j.s ≤ m) (mn : m+n ≤ N)
    (no : ∀ i, m ≤ i+highN j.s → i ≤ m+n → ¬hot j z a i) : DryRow j z (a+m) n := by
  have P := C.part mn
  refine ⟨P.fund,P.warm,P.tests,fun k k0 kQ v l h => ?_⟩
  · obtain ⟨r,rfl⟩ : ∃ r, m = highN j.s+r := ⟨m-highN j.s,by omega⟩
    have start : date (a+r) 0 ≤ v := by
      have : date (a+(highN j.s+r)) 0 = date (a+r) 0+((highN j.s:ℕ):Time) := by unfold date; push_cast; ring
      rw [this] at l
      exact le_of_add_le_add_right l
    refine cold_of (a := a+r) (N := highN j.s+n) (fun i iN on => ?_) k0 kQ start (h.trans ?_)
    · unfold hot at on
      rw [date_shift] at on
      exact no (r+i) (by omega) (by omega) on
    · rw [date_shift,date_shift]; exact date_le.mpr (by omega)

end
end Gacs.Paper.SteadyBirth
