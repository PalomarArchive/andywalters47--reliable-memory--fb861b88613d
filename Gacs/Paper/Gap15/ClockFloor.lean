module

public import Gacs.Paper.Gap15.ClockInnerTrace

/-! G · §16.4 → §20.2. Consumer §17.2. A solid ordinary row with one early interior reference for (66 Q + 46) upper dwells has reached age N at every pitch at least N+22 from both ends. No arm hypotheses, cap on N, initial clocks, or boundary port assumptions. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage.Solid
variable {p : Design} {δ : ℝ} {j : Stage p δ} {o : ℤ} {w : Time} {i : ℕ}


theorem cone_bound (h : j.Solid o a b) (inner : 0 < i ∧ i+1 < j.s.Q)
    (low : ∀ u ∈ Set.Ico a b, j.belowAt o i u) (now : clipped j o x b) :
    b ≤ a + (66*j.s.Q+45:Time)*j.s.high := by
  obtain ⟨c,cost,r⟩ := h.cone_timed inner low now
  have limit := Twenty.timeline j.r j.h r
  rw [j.pin_cost] at limit
  have bill : 2814 + Twenty.slope j.r j.h ⟨x,b⟩ 0 + c ≤ 66*j.s.Q+45 := by
    have bound := now.2
    unfold Twenty.slope
    norm_num [initialFee,linkPrice,p₁,p₀] at cost ⊢
    omega
  apply limit.trans
  have money := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=Time) |>.mpr bill)
    (zero_le : (0:Time) ≤ j.s.high)
  rw [add_assoc]
  apply add_le_add_right
  push_cast at money ⊢
  simpa only [add_mul,add_assoc] using money

theorem low_age (h : j.Solid o a b) (inner : 0 < i ∧ i+1 < j.s.Q)
    (low : ∀ u ∈ Set.Ico a b, j.belowAt o i u)
    (late : a+(66*j.s.Q+46:Time)*j.s.high ≤ b)
    (inside : recessed j.s (n+64) k) :
    n ≤ (stateRow j.r j.h o b k).age.val := by
  by_contra! small
  unfold recessed at inside
  have kq : k < j.s.Q := by omega
  have row := h.row b ⟨h.order,le_rfl⟩
  let y := Nineteen.place j.s o k
  let z := headAt j.r j.h ⟨y,b⟩
  have m : z.kind = .member := (row.2.2 k kq).2
  have law : Twelve.legal z.toHead := j.legal_read y b
  have loc : innerAddr j.s z.addr := by simpa only [Twelve.legal,m] using law
  have eq : z.addr.val = (k:ℤ) :=
    (Int.emod_eq_of_lt loc.1 loc.2).symm.trans (row.1.2 k kq)
  have now : clipped j o y b := by
    refine ⟨j.row_resident row kq,?_⟩
    change z.age.val < n at small
    change 2*(z.age.val + 0*j.s.U + (z.addr.val-(j.s.Q:ℤ)/2).natAbs + 64) ≤ j.s.Q
    rw [eq,zero_mul]
    omega
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have lt : (66*j.s.Q+45:Time) < 66*j.s.Q+46 :=
    add_lt_add_right (by norm_num) _
  exact (add_lt_add_right (mul_lt_mul_of_pos_right lt pos) a).not_ge
    (late.trans (h.cone_bound inner low now))

end Stage.Solid

end
end Gacs.Paper.Frontier
