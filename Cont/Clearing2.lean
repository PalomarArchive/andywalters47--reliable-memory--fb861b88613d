module

public import Cont.Rootless

/-! **The empty spot, with the short lifetime.** The statements of `Clearing` with `shortlife` in place of the lifetime of an arm. A
`shortlife` is less than one part in 5000 of the upper period (`shortlife_small`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Ext
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {x y z : ℤ} {a N n r : ℕ} {D : Bool}

/-- **An arm cell had its root within `shortlife`.** -/
theorem rooted_short (sites : ∀ i : ℤ, |i| ≤ j.s.Q → Site j (pt j y i) a N) (late : shortlife j ≤ n) (nN : n ≤ N)
    (w : wing j y D (date a n)) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ j.s.Q ∧ away j.s D (j.data y (date a n)).repair.addr.val = m ∧
      ∃ i, n ≤ i+shortlife j ∧ i ≤ n ∧ claim j (rootBase j y D m) (endAddr j.s D) (date a i) := by
  have far : 1 ≤ away j.s D (j.data y (date a n)).repair.addr.val ∧ away j.s D (j.data y (date a n)).repair.addr.val ≤ j.s.Q :=
    wing_away (c := (j.data y (date a n)).repair.toCell) w (j.data y (date a n)).core.property
  obtain ⟨m,e⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ away j.s D (j.data y (date a n)).repair.addr.val by omega)
  have m1 : 1 ≤ m := by omega
  have mQ : m ≤ j.s.Q := by omega
  refine ⟨m,m1,mQ,e,?_⟩
  by_contra no
  refine extinct_short (o := back j y D m) (r := n-shortlife j) (m := m) (D := D) (N := n) (fun k kQ => ?_)
    (fun i lo hi h => no ⟨i,by omega,hi,rootAt_claim h⟩) m1 mQ ?_ le_rfl ?_
  · rw [spot_back]
    refine (sites _ ?_).first nN
    rw [abs_mul,show |sign D| = 1 by cases D <;> rfl,one_mul,abs_le]
    constructor <;> omega
  · omega
  · unfold onAt
    rw [spot_home]
    exact ⟨w,e⟩

theorem life_sum {Q H D V : ℕ} (hD : D ≤ 134*V+67*Q+670*Q+2) (hV : V ≤ 10200000001*Q) (q : 210 ≤ Q) :
    Q*(801*H)+(D*H+264*(Q*H)+267*H) ≤ (1366800002000*Q)*H := by
  have e : Q*(801*H)+(D*H+264*(Q*H)+267*H) = (801*Q+D+264*Q+267)*H := by ring
  rw [e]
  exact Nat.mul_le_mul_right _ (by omega)

end
end Gacs.Paper.SteadyBirth.Ext
