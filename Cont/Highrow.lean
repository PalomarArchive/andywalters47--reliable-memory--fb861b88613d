module

public import Cont.Oneline
public import Cont.Laststep
public import Cont.Pacedrow
public import Cont.Retired3

/-! **A whole row near the end of its period.** Two neighbours in a whole row have ages one apart at most, or the inner one has begun a new
period and the outer one stands at the last age. While every pitch is either low (age ≤ Q) or high (within 1403·Q ages of the end), the
high ones climb to the last age and cross it, from the centre outward, whatever their retire bits are. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m m₀ T : ℕ}

/-- The ages of an inner cell and of its outer neighbour in one row. -/
def stepIn (U x y : ℕ) : Prop := (y ≤ x ∧ x ≤ y+1) ∨ (x = 0 ∧ y+1 = U)

/-- **Two neighbours of a whole row.** -/
theorem pair_ages (w : touch j z a n k) :
    (k < center j.s → stepIn j.s.U (rowAge j z a (k+1) n) (rowAge j z a k n)) ∧
      (center j.s ≤ k → stepIn j.s.U (rowAge j z a k n) (rowAge j z a (k+1) n)) := by
  obtain ⟨c0,c1,ct⟩ := w
  have U4 : 4*j.s.Q ≤ j.s.U := le_add_self
  have two := two_le j
  unfold Stage.contact at ct
  rw [near_right] at ct
  obtain ⟨_,_,w,_,_⟩ := ct
  have a0 : ((j.occupant (pt j z k) (date a n)).addr.val:ℤ) = k := c0.2
  have a1 : ((j.occupant (pt j z (k+1)) (date a n)).addr.val:ℤ) = k+1 := c1.2
  have q0 : (rowAge j z a k n) = (j.occupant (pt j z k) (date a n)).age.val := rfl
  have q1 : (rowAge j z a (k+1) n) = (j.occupant (pt j z (k+1)) (date a n)).age.val := rfl
  have key : consistentTime (j.occupant (pt j z k) (date a n)) (j.occupant (pt j z (k+1)) (date a n)) := by
    rcases w with w|w
    · exact .inl w.1
    · exact .inr w.crossing
  rw [q0,q1]
  unfold consistentTime common straddle Thirteen.ahead Thirteen.layer cutPair centerDist at key
  have eU : (atLevel p.base j.n).U = j.s.U := rfl
  have ec : center (atLevel p.base j.n) = center j.s := rfl
  rw [a0,a1,ec] at key
  have h1 := abs_cases (k-center j.s)
  have h2 := abs_cases (k+1-center j.s)
  unfold stepIn
  refine ⟨fun h => ?_,fun h => ?_⟩ <;> omega

/-- **One date of a member** which is not frozen: its age stays, goes one up, or begins again after the last age. -/
theorem Window.age_walk (W : Window j z a N) (early : highN j.s ≤ n+1) (nN : n+1 ≤ N) (k0 : 0 ≤ k) (kQ : k < j.s.Q)
    (c0 : claim j z k (date a n)) (c1 : claim j z k (date a (n+1))) (cold : (j.A.F (j.A.h (pt j z k) (date a n))).frozen.val = 0) :
    rowAge j z a k (n+1) = rowAge j z a k n ∨ rowAge j z a k (n+1) = rowAge j z a k n+1 ∨
      (rowAge j z a k (n+1) = 0 ∧ rowAge j z a k n+1 = j.s.U) := by
  by_cases same : j.A.h (pt j z k) (date a (n+1)) = j.A.h (pt j z k) (date a n)
  · left
    unfold rowAge
    rw [same]
  have mem : (j.A.F (j.A.h (pt j z k) (date a n))).kind = .member := c0.1
  obtain ⟨u,C⟩ := W.call_of (k := k) (n := n) (by omega) (by omega) early nN (next_date same) (.inl c0.1)
  have S := C.spread
  have un := C.lt
  have held : j.A.h (pt j z k) (date a n) = j.A.h (pt j z k) (date a u) := S.2.2.1 n (by omega) (by omega)
  have top : (j.A.F (j.A.h (pt j z k) (date a u))).age.val < j.s.U := (j.A.F (j.A.h (pt j z k) (date a u))).age.isLt
  rw [held] at cold mem
  have f := j.physical (atTime j.A.h (date a u)) (pt j z k) _ C.made
  unfold rowAge
  rw [held]
  rcases Nat.lt_or_ge ((j.A.F (j.A.h (pt j z k) (date a u))).age.val) (j.s.U-1) with low|high
  · exact (calm_owed f mem c1.1 cold (.inr low)).1.imp id .inl
  · have e : (j.A.F (j.A.h (pt j z k) (date a u))).age.val = j.s.U-1 := by omega
    rcases last_step f mem c1.1 e cold with h|⟨h,_⟩
    · exact .inr (.inr ⟨h,by omega⟩)
    · exact .inl (h.trans e.symm)

end
end Gacs.Paper.SteadyBirth
