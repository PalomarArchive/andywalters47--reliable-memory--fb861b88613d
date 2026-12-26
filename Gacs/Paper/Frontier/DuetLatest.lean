module

public import Gacs.Paper.Frontier.DuetLatestGoal

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

theorem roundDown (h : belonging j.A o x b) :
    belonging j.A o x ⌊b⌋₊ := (Cradle.Splice.seenFloor
      (show Owned j o x b (atCell j.A ⟨x,b⟩).color from ⟨h,rfl⟩)).1

theorem fullTick (s : Level) : 1 ≤ 600*(s.Q:Time)*s.high := by
  have one : 1 ≤ s.high := by
    unfold Level.high
    exact_mod_cast (show 1 ≤ Eleven.upper s.plan.R s.n from
      (scales_pos s.plan.large s.n).2.2)
  have size := (stages s).1
  exact one.trans (le_mul_of_one_le_left zero_le
    (by exact_mod_cast (show 1 ≤ 600*s.Q by omega)))

theorem firstFrom (m : belonging j.A o y t) (start : a ≤ t)
    (clear : a = 0 ∨ ∀ x q, a ≤ q → q ≤ a+600*(j.s.Q:Time)*j.s.high →
      ¬belonging j.A o x q) :
    ∃ (x : ℤ) (n : ℕ), a ≤ n ∧ (n:Time) ≤ t ∧ AfterGap (g:=g) j o x n := by
  have guard (x : ℤ) (q : Time) (lo : a ≤ q) (occ : belonging j.A o x q) :
      a ≤ ⌊q⌋₊ ∧ (∀ v, (v:Time) < q → q ≤ v+600*(j.s.Q:Time)*j.s.high → a ≤ v) := by
    rcases clear with e|e
    · rw [e]
      exact ⟨zero_le,fun _ _ _ => zero_le⟩
    have large := lt_of_not_ge (fun bound => e x q lo bound occ)
    have first := (add_le_add_right (fullTick j.s) a).trans_lt large
    exact ⟨(le_of_add_le_add_right (first.trans (Nat.lt_floor_add_one q)).le),
      fun _ _ cost => (lt_of_add_lt_add_right (large.trans_le cost)).le⟩
  let P (n : ℕ) := a ≤ (n:Time) ∧ ∃ x, belonging j.A o x n
  have existsP : ∃ n, P n := ⟨_,(guard y t start m).1,y,roundDown m⟩
  obtain ⟨an,x,h⟩ := Nat.find_spec existsP
  have small := Nat.find_min' existsP (m:=⌊t⌋₊) ⟨(guard y t start m).1,y,roundDown m⟩
  refine ⟨x,_,an,(Nat.cast_le.mpr small).trans (Nat.floor_le zero_le),h,?_⟩
  intro u v older near hit
  have av := (guard x _ an h).2 v older near
  exact Nat.find_min existsP ((Nat.floor_lt zero_le).mpr older)
    ⟨(guard u v av hit).1,u,roundDown hit⟩

theorem latest : Latest := by
  intro g j o y t home
  let P (n : ℕ) := ∃ x, AfterGap (g:=g) j o x n
  obtain ⟨x,n,_,before,first⟩ := firstFrom home (a:=0) zero_le (.inl rfl)
  have got : P (Nat.findGreatest P ⌊t⌋₊) :=
    Nat.findGreatest_spec (P:=P) (Nat.le_floor before) ⟨x,first⟩
  obtain ⟨z,r⟩ := got
  refine ⟨z,_,r,(Nat.cast_le.mpr (Nat.findGreatest_le (P:=P) _)).trans (Nat.floor_le zero_le),?_⟩
  intro x q qt m
  have integer : (⌊q⌋₊:Time) = q := by
    apply (Nat.floor_le zero_le).eq_or_lt.resolve_right
    intro lt
    exact m.2 x _ lt ((Nat.lt_floor_add_one q).le.trans
      (add_le_add_right (fullTick j.s) _)) (roundDown m.1)
  have p : P ⌊q⌋₊ := ⟨x,integer.symm ▸ m⟩
  exact integer.ge.trans (Nat.cast_le.mpr (Nat.le_findGreatest (Nat.floor_mono qt) p))

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

