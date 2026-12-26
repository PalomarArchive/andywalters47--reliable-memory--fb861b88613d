module

public import Cont.Rootfirst
public import Cont.Slowrow
public import Cont.Stagelaw

/-! **The growth window of a sender is long.** On a clean stretch the end cell of the row spends more than 132 lower dwells on each
age, so `growN` upper dwells bring it up by at most `growR` ages, less than the growth window. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Control Gap15
open Gacs.Paper.Frontier Gacs.Paper.Frontier.WorkBand
open Stage Stage.Ballot Stage.Pending
open scoped Classical ENNReal
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ} {lo hi : Time} {a N : ℕ}

/-- The upper dwells of the growth window which we use. -/
def growN (j : Stage D δ) : ℕ := 300000000000*j.s.Q

/-- The ages passed in that time, at most. -/
def growR (j : Stage D δ) : ℕ := 2300000000*j.s.Q

theorem grow_fit (j : Stage D δ) : growR j+6 ≤ expandAges*j.s.Q := by
  have q := (stages j.s).1
  have : expandAges = 3000000000 := rfl
  rw [this]
  unfold growR
  omega

/-- Each date of the strip lies in one grid step. -/
theorem floor_date {u : Time} (l : date a 0 ≤ u) : ∃ m, date a m ≤ u ∧ u < date a (m+1) ∧ ∀ y, j.h y u = j.h y (date a m) := by
  have lo : a+0 ≤ ⌊u⌋₊ := Nat.le_floor l
  refine ⟨⌊u⌋₊-a,?_,?_,fun y => ?_⟩ <;> unfold date
  · rw [show a+(⌊u⌋₊-a) = ⌊u⌋₊ by omega]; exact Nat.floor_le zero_le
  · rw [show a+(⌊u⌋₊-a+1) = ⌊u⌋₊+1 by omega]; push_cast; exact Nat.lt_floor_add_one u
  · rw [show a+(⌊u⌋₊-a) = ⌊u⌋₊ by omega]; exact floor_state (j := j) y u

/-- **The end cell of a clean stretch ages slowly.** -/
theorem stretch_rise (b : Stretch j o lo hi (j.s.Q/2)) (C : Clean j o a N) (from₀ : lo+2818*j.s.high ≤ date a 0) (to₀ : date a N ≤ hi)
    (full : hi < date a (N+1)) {i : ℕ} (iQ : i < j.s.Q) {u q : Time} (u0 : date a 0 ≤ u) (uq : u ≤ q) (qh : q ≤ hi)
    (near : q ≤ u+(growN j:Time)*j.s.high) : heightAt j o i q ≤ heightAt j o i u+growR j := by
  have hN := highN_pos j
  have lp := low_pos j.s
  have hc : ((highN j.s:ℕ):Time) = j.s.high := high_cast j.s
  have lined := lined_of_strip b.strip (a := a) (r := 0) (N := N) from₀ to₀
  obtain ⟨m,m1,m2,em⟩ := floor_date (j := j) u0
  obtain ⟨n,n1,n2,en⟩ := floor_date (j := j) (u0.trans uq)
  have nN : n ≤ N := by have := date_lt.mp ((n1.trans qh).trans_lt full); omega
  have mn : m ≤ n := by have := date_lt.mp ((m1.trans uq).trans_lt n2); omega
  have far : n ≤ m+growN j*highN j.s := by
    have h : date a n < date a (m+1+growN j*highN j.s) := by
      rw [date_add,Nat.cast_mul,hc]
      exact (n1.trans near).trans_lt (by gcongr)
    have := date_lt.mp h
    omega
  have eq (t : Time) (r : ℕ) (e : ∀ y, j.h y t = j.h y (date a r)) : heightAt j o i t = rowAge j o a (i:ℤ) r := by
    change (j.A.F (j.A.h (Nineteen.place j.s o i) t)).age.val = _
    rw [show j.A.h (Nineteen.place j.s o i) t = j.A.h (Nineteen.place j.s o i) (date a r) from e _]
    rfl
  rw [eq u m em,eq q n en]
  obtain ⟨k,le,sp⟩ := (C.rowsites (i:ℤ) (by omega) (by omega)).slow_member mn nN
    (fun q _ y => (lined.1.row q (Nat.zero_le _) (by omega) i (by omega) (by omega)).1)
    (fun q _ y => (lined.1.row q (Nat.zero_le _) (by omega) i (by omega) (by omega)).2.1)
    (fun q _ y => by have := lined.2 q (Nat.zero_le _) (by omega) i (by omega) (by omega); omega)
  have r := ratio j.s
  have g : growN j = 300000000000*j.s.Q := rfl
  have g' : growR j = 2300000000*j.s.Q := rfl
  have size := (stages j.s).1
  have r1 := Nat.mul_le_mul_left (growN j) r
  have key : 402*k*lowN j.s ≤ (403*growN j+402)*lowN j.s := by
    have e1 : growN j*(402*highN j.s) = 402*(growN j*highN j.s) := by ring
    have e2 : growN j*(403*lowN j.s) = 403*growN j*lowN j.s := by ring
    rw [e1,e2] at r1
    have e3 : 402*k*lowN j.s = 402*(k*lowN j.s) := by ring
    rw [e3,Nat.add_mul]
    omega
  have := Nat.le_of_mul_le_mul_right key lp
  omega

end
end Gacs.Paper.SteadyBirth
