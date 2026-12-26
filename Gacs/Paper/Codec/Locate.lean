module

public import Gacs.Paper.Codec.Encode
public import Gacs.Paper.Codec.Trials

/-! Decoder for §19.1. A fixed-order square solve on the broadcast binary syndrome rows, then one location test and one correction at each old address. -/

@[expose] public section

namespace Gacs.Paper.RS.Wire
open Gacs.Strong (Word)
open Polynomial
variable {d : ℕ}

open Matrix
variable {N r t : ℕ}

def scan (v : Fin N → Row d) (j : ℕ) : Row d :=
  cache (total (fun i => mul (v i) (power (point d i.val) (j+1))))

def square (r : ℕ) (u : ℕ → Row d) : Square d r := fun i j => u (i.val+j.val)

/-- The local solve depends on at most the first 2r moments. -/
structure Solution (d r : ℕ) where
  inv : Square d r
  roots : Fin r → Row d

def solve (r : ℕ) (u : ℕ → Row d) : Solution d r :=
  let a := inverse (square r u)
  ⟨a,applyTo a (fun i => u (i.val+r))⟩

def locator (z : Solution d r) (x : Row d) : Row d :=
  plus (total (fun i => mul (z.roots i) (power x i.val))) (power x r)

def gain (z : Solution d r) (x : Row d) : Row d :=
  let v := table (fun i : Fin r => power x i.val)
  let w := total fun j => mul (cache (total fun i => mul (v i) (z.inv i j))) (v j)
  reciprocal (mul x (cache w))

def fixAt (z : Solution d r) (x old : Row d) :=
  if empty (locator z x) then cache (plus old (gain z x)) else old

def trial (r : ℕ) (u : ℕ → Row d) (v : Fin N → Row d) :=
  let z := solve r u
  table fun i => fixAt z (point d i.val) (v i)

noncomputable section

theorem scan_exact (room : N+1 ≤ 2^width d) (v : Fin N → Row d) :
    value ∘ scan v = moment (binaryPoints d room) (value ∘ v) := by
  funext j
  simp only [scan,cache_id,Function.comp_apply,value_total,value_mul,value_power]
  rfl

theorem solve_exact (u : ℕ → Row d) :
    matrix (solve r u).inv = (hankel r (value ∘ u))⁻¹ ∧
    (value ∘ (solve r u).roots) = compute r (value ∘ u) := by
  have s : matrix (square r u) = hankel r (value ∘ u) := rfl
  constructor
  · exact (inverse_value _).trans (congrArg (·⁻¹) s)
  · change value ∘ applyTo (inverse (square r u)) (fun i => u (i.val+r)) = _
    rw [apply_value,inverse_value,s,compute]
    have e : rhs r (value ∘ u) = value ∘ (fun i : Fin r => u (i.val+r)) := by
      funext i
      exact neg _
    rw [e]

theorem locator_exact (u : ℕ → Row d) (x : Row d) :
    value (locator (solve r u) x) = test (compute r (value ∘ u)) (value x) := by
  rw [locator,value_plus,value_total,test,← (solve_exact (r := r) u).2]
  simp only [Function.comp_apply,value_mul,value_power]

theorem gain_exact (u : ℕ → Row d) (x : Row d) :
    value (gain (solve r u) x) = amplitude r (value ∘ u) (value x) := by
  rw [amplitude,weight,← (solve_exact (r := r) u).1]
  simp only [gain,table_id,value_reciprocal,value_mul,cache_id,value_total,value_power,matrix,of_apply]

theorem fix_exact (u : ℕ → Row d) (x a : Row d) :
    value (fixAt (solve r u) x a) = localTrial r (value ∘ u) (value x) (value a) := by
  classical
  simp only [fixAt,empty_iff,locator_exact,localTrial]
  split
  next => rw [cache_id,value_plus,gain_exact,sub_eq_add_neg,neg]
  next => rfl

theorem trial_exact (room : N+1 ≤ 2^width d) (u : ℕ → Row d)
    (v : Fin N → Row d) (eq : ∀ j < 2*t, u j = scan v j) (k : r ≤ t) :
    (value ∘ trial r u v) = sweep (binaryPoints d room) (value ∘ v) r := by
  classical
  have e : ∀ j < 2*t, (value ∘ u) j = moment (binaryPoints d room) (value ∘ v) j := by
    rw [← scan_exact room v]
    intro j hj
    exact congrArg value (eq j hj)
  obtain ⟨m,vv⟩ := hankel_depends k e
  funext i
  rw [trial,table_id,Function.comp_apply,fix_exact,sweep]
  unfold localTrial compute amplitude weight
  rw [m,vv]
  rfl

end

end Gacs.Paper.RS.Wire
