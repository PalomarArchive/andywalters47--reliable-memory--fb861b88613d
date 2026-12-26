module

public import Gacs.Paper.Uniform.LiveParityCarry

/-! §19.1. The scan transports the selected value from every
interior column, preserving the previous local value at every
column without a selected source. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


variable {x : Trace} {N src : ℕ} {dir : Bool} {a : Choice}

theorem enters (p : Sweeps N src true a x t) (h : i+r < N) :
    x (beat t r) i carrier = x t (i+r) src := by
  induction r generalizing i with
  | zero => exact first p h
  | succ r ih =>
    rw [shift p (by omega) (by omega),pull,ite_eq_left (by simp only [ite_true];omega)]
    change x (beat t r) (i+1) carrier = _
    rw [ih (by omega),show i+1+r=i+(r+1) by omega]

theorem leaves (p : Sweeps N src false a x t) (h : i < N) (e : r ≤ i) :
    x (beat t r) i carrier = x t (i-r) src := by
  induction r generalizing i with
  | zero => exact first p h
  | succ r ih =>
    rw [shift p h (by omega),pull,ite_eq_left (by simp only [Bool.false_eq_true,ite_false];omega)]
    change x (beat t r) (i-1) carrier = _
    rw [ih (by omega) (by omega),show i-1-r=i-(r+1) by omega]

variable (p : Sweeps N src dir a x t)
include p

theorem idle (h : i < N) (b : u ≤ v) (c : v ≤ N)
    (e : ∀ z, u ≤ z → z < v → a z i = .ignore) :
    x (beat t v) i result = x (beat t u) i result := by
  induction v with
  | zero => rw [show u=0 by omega]
  | succ v ih =>
    by_cases q : u=v+1
    · rw [q]
    rw [take_step p h (by omega),e v (by omega) (by omega),Mode.use]
    exact ih (by omega) (by omega) (fun z l f => e z l (by omega))

theorem captured (h : i < N) (b : r < N) (q : a r i = .take)
    (e : ∀ z, r < z → z < N → a z i = .ignore) :
    x (t+span N) i result = x (beat t r) i carrier := by
  rw [← show beat t N = t+span N from rfl,idle p h b le_rfl e,take_step p h b,q]
  rfl

theorem passed (h : i < N) (q : ∀ z < N, a z i = .ignore) :
    x (t+span N) i result = x t i result := by
  have h₀ := p 0 (by unfold span;omega) i h result (by decide)
  rw [sweep,ite_eq_left rfl,other _ (by decide),actBit] at h₀
  exact (idle p h (Nat.zero_le N) le_rfl (fun z _ => q z)).trans h₀


end
end Gacs.Paper.Uniform.Live.Parity

