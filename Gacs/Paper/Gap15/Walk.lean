module

public import Gacs.Paper.Gap15.Moves

/-! G → 15.16 and 15.12(2). Keep separate accounts for the number of changes and for time spent serving the same boundary. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

def turns := 2*healSpan+1
variable {s : Level} {S D : Type} {A : Scene s S D} {a b : Time}

def phaseNumber (v : Tip s) : ℕ :=
  if flag v then 2*healSpan-v.debt else v.debt

def count (v : Tip s) : ℤ := base v * turns + phaseNumber v

/-- The discrete counter increases at every motion. A return
through a previously visited site consumes a distinct return slot. -/
theorem Motion.counted {v w : Tip s} {d : Stay A v a b} (m : Motion d w) :
    count v+1 ≤ count w := by
  have p := debt_bound v
  have q := debt_bound w
  cases m with
  | outward z =>
    have e : base z.tip = base v := by simp [base,Revival.tip]
    unfold count phaseNumber
    rw [e,z.clock.1]
    have g : z.tip.debt = v.debt+1 := rfl
    cases flag z.tip <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  | back site same h =>
    have i : flag w = true := h.mark.2
    have l : w.debt < v.debt := by unfold base at same; omega
    unfold count phaseNumber
    rw [same,i]
    cases flag v <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  | beyond exit =>
    have e : base v < base w := exit.trans_le (le_add_of_nonneg_right (by positivity))
    unfold count phaseNumber turns
    cases flag v <;> cases flag w <;>
      norm_num [healSpan,delta] at * <;> omega

/-- Read history on a fixed lattice. Each complete change uses
the actual local countdown. Consecutive segments share their
returning state including its physical marker. -/
structure Walk (A : Scene s S D) (n : ℕ) where
  edge : ℕ → Tip s
  time : ℕ → Time
  origin : ℤ
  step : ∀ i < n, ∃ d : Stay A (edge i) (time i) (time (i+1)),
    d.site = origin + (edge i).x*s.B ∧ Motion d (edge (i+1))

namespace Walk
variable {n : ℕ} (z : Walk A n)

def net (i : ℕ) := (z.edge i).x-(z.edge 0).x

/-- Charge an arbitrary prefix. The counting and physical clocks
use the same changes, including all reversals. -/
theorem telescoping (i : ℕ) (l : i ≤ n) :
    count (z.edge 0)+i ≤ count (z.edge i) ∧
    ∃ k : ℕ, z.time i ≤ z.time 0+(k:Time)*s.high ∧
      paidSteps (z.edge 0)+k ≤ paidSteps (z.edge i) := by
  induction i with
  | zero => exact ⟨by simp,0,by simp,by simp⟩
  | succ i ih =>
    obtain ⟨e,k,h,c⟩ := ih (by omega)
    obtain ⟨d,_,m⟩ := z.step i l
    obtain ⟨v,f,r,_⟩ := m.price
    have t := m.counted
    refine ⟨by omega,k+v,?_,by omega⟩
    rw [Nat.cast_add,add_mul,←add_assoc]
    exact f.trans (add_le_add_left h _)

/-- The net position cannot stay bounded as the number of turns
grows. An unfinished outward excursion is charged just once. -/
theorem moves (i : ℕ) (l : i ≤ n) :
    (i:ℤ) ≤ (z.net i + (healSpan:ℤ)+1)*turns := by
  have e := (z.telescoping i l).1
  have y := debt_bound (z.edge i)
  unfold count phaseNumber base at e
  unfold net
  cases flag (z.edge i) <;> cases flag (z.edge 0) <;>
    norm_num [turns,healSpan,delta] at * <;> omega

/-- Allow the final exposed interval even before a move occurs.
The deficit is still only one arm, regardless of the number of
earlier completed or repeated revivals. -/
theorem timed (i : ℕ) (l : i ≤ n) (u : Time)
    (r : u ≤ z.time i + (retreatCost (z.edge i):Time)*s.high) :
    ∃ k : ℕ, u ≤ z.time 0+(k:Time)*s.high ∧
      (k:ℤ) ≤ (z.net i+(healSpan:ℤ)+1)*armCost := by
  obtain ⟨v,h,c⟩ := (z.telescoping i l).2
  have f := local_budget (z.edge i)
  have g := debt_bound (z.edge i)
  refine ⟨v+retreatCost (z.edge i),?_,?_⟩
  · rw [Nat.cast_add,add_mul,←add_assoc]
    exact r.trans (add_le_add_left h _)
  · unfold paidSteps base at c
    unfold net
    norm_num [armCost,outCost,returnCost,markDelay,p₂,p₀,healSpan,delta] at c f g ⊢
    omega

end Walk

end
end Gacs.Paper.Gap15
