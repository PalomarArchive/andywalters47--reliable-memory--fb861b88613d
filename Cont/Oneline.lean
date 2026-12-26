module

public import Cont.RowclockC

/-! The clock of one member (the statements of `RowclockC` for one pitch, with a hypothesis on this pitch only). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m m₀ T K : ℕ}

/-- From m₀ to N the claim k stands, is not frozen, and is under the order to retire or below the last age. -/
def Mem1 (j : Stage p d) (z : ℤ) (a : ℕ) (k : ℤ) (m₀ N : ℕ) : Prop := ∀ i, m₀ ≤ i → i ≤ N →
  claim j z k (date a i) ∧ (j.A.F (j.A.h (pt j z k) (date a i))).frozen.val = 0 ∧
    ((j.A.F (j.A.h (pt j z k) (date a i))).doomed = true ∨ (j.A.F (j.A.h (pt j z k) (date a i))).age.val < j.s.U-1)

namespace Window
variable (W : Window j z a N)
include W

variable (L : Mem1 j z a k m₀ N) (early : highN j.s ≤ m₀)
include L early

/-- One date of a member of the row. -/
theorem one_step (k0 : 0 ≤ k) (kQ : k < j.s.Q) (mn : m₀ ≤ n) (nN : n+1 ≤ N) :
    (rowAge j z a k (n+1) = rowAge j z a k n ∨ rowAge j z a k (n+1) = rowAge j z a k n+1) ∧
      (rowAge j z a k (n+1) = rowAge j z a k n → rowLeft j z a k (n+1) ≤ max (rowLeft j z a k n) 65) := by
  by_cases same : j.A.h (pt j z k) (date a (n+1)) = j.A.h (pt j z k) (date a n)
  · have e : j.data (pt j z k) (date a (n+1)) = j.data (pt j z k) (date a n) := congrArg (fun q => (j.cell q).2) same
    unfold rowAge rowLeft
    rw [same,e]
    exact ⟨.inl rfl,fun _ => le_max_left _ _⟩
  obtain ⟨c0,cold,md⟩ := L n mn (by omega)
  obtain ⟨c1,_,_⟩ := L (n+1) (by omega) nN
  have mem : (j.A.F (j.A.h (pt j z k) (date a n))).kind = .member := c0.1
  have sw := next_date same
  obtain ⟨u,C⟩ := W.call_of (k := k) (n := n) (by omega) (by omega) (by omega) nN sw (.inl c0.1)
  have S := C.spread
  have un := C.lt
  have held : j.A.h (pt j z k) (date a n) = j.A.h (pt j z k) (date a u) := S.2.2.1 n (by omega) (by omega)
  have e : j.data (pt j z k) (date a n) = j.data (pt j z k) (date a u) := congrArg (fun q => (j.cell q).2) held
  rw [held] at cold md mem
  have st := calm_owed (j.physical (atTime j.A.h (date a u)) (pt j z k) _ C.made) mem c1.1 cold md
  have a1 : rowAge j z a k (n+1) = (j.A.F (j.A.h (pt j z k) (date a u))).age.val ∨
    rowAge j z a k (n+1) = (j.A.F (j.A.h (pt j z k) (date a u))).age.val+1 := st.1
  have a2 : rowAge j z a k (n+1) = (j.A.F (j.A.h (pt j z k) (date a u))).age.val →
      rowLeft j z a k (n+1) ≤ max (marchLeft (j.data (pt j z k) (date a u)).marchWait-1) 65 := fun h => (st.2 h).1
  unfold rowAge at a1 a2 ⊢
  unfold rowLeft at a2 ⊢
  rw [held,e]
  exact ⟨a1,fun h => (a2 h).trans (by omega)⟩

theorem one_mono (k0 : 0 ≤ k) (kQ : k < j.s.Q) (mm : m₀ ≤ m) (mn : m ≤ n) (nN : n ≤ N) :
    rowAge j z a k m ≤ rowAge j z a k n := by
  induction n, mn using Nat.le_induction with
  | base => exact le_rfl
  | succ n mn ih =>
    have := ih (by omega)
    have := (W.one_step L early k0 kQ (n := n) (by omega) nN).1
    omega

/-- The calls left of a member which keeps its age do not rise above 65 again. -/
theorem one_keep (k0 : 0 ≤ k) (kQ : k < j.s.Q) (mm : m₀ ≤ m) (mn : m ≤ n) (nN : n ≤ N)
    (same : rowAge j z a k n = rowAge j z a k m) : rowLeft j z a k n ≤ max (rowLeft j z a k m) 65 := by
  induction n, mn using Nat.le_induction with
  | base => exact le_max_left _ _
  | succ n mn ih =>
    have k1 := W.one_mono L early k0 kQ mm mn (by omega)
    have st := W.one_step L early k0 kQ (n := n) (by omega) nN
    have i1 := ih (by omega) (by omega)
    have := st.2 (by omega)
    omega

/-- **The sharp stall.** A member which keeps one age below the last for 132 upper dwells, with at most 132 calls left at the
start, is held by a neighbour at some date of the last 66 dwells. -/
theorem one_stall (k0 : 0 ≤ k) (kQ : k < j.s.Q) (mm : m₀ ≤ m) (mn : m+132*highN j.s ≤ n) (nN : n ≤ N)
    (same : rowAge j z a k n = rowAge j z a k m) (low : rowAge j z a k n+1 < j.s.U) (start : rowLeft j z a k m ≤ 132) :
    ∃ i, m+66*highN j.s ≤ i ∧ n ≤ i+66*highN j.s ∧ i ≤ n ∧ ∃ dir, ¬Ext.looseAt j (pt j z k) (date a i) dir := by
  have ages (i : ℕ) (mi : m ≤ i) (iN : i ≤ n) : rowAge j z a k i = rowAge j z a k m := by
    have k1 := W.one_mono L early k0 kQ mm mi (by omega)
    have k2 := W.one_mono L early k0 kQ (by omega) iN nN
    omega
  refine W.mem_stall k0 kQ (by omega) mn nN (fun i x y => L i (by omega) (by omega)) ages (by omega) (fun b c x y v => ?_) start
  exact W.one_keep L early k0 kQ (by omega) y (by omega) (by have := ages b x (by omega); have := ages c (by omega) v; omega)

end Window
end
end Gacs.Paper.SteadyBirth
