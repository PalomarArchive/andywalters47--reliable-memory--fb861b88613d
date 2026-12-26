module

public import Gacs.Paper.Frontier.CradleDatedGoal

/-! §19.13. Date all polls on a common strip with one terminal writer and measured neighboring skew. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}

open Nineteen Uniform.Live
variable {p : Design} {δ : ℝ} {r : Stage p δ}

/-- A terminal writer can already be read within the last 1569Q
ages at the earlier common date. This pays even for an initial
partial dwell and uses no assumptions about March rate. -/
theorem warm (funds : funded r.s) (cover : Survey r o a t) (i : ℕ) (site : i < r.s.Q)
    (old : Mature (atCell r.A ⟨pitch r o i,t⟩) (768*r.s.Q))
    (past : a+r.s.high < u) (fee : u+oldLag r.s r.s.Q = t) :
    r.s.U-1 ≤ posAge r (pitch r o i) u + 1569*r.s.Q := by
  let y := pitch r o i
  obtain ⟨c,faces⟩ := cover.site (l:=i) (by unfold innerAddr;omega)
  have survey := cover i site
  have max := (stages r.s).1
  have cost : 768*r.s.Q ≤ lossJ r.s := by
    unfold lossJ budgetJ
    rw [show attribUnits=846302829 by decide]
    omega
  have stable := c.old_unbroken (r.table funds) r.orders survey.span old cost
  have order : u ≤ t := le_self_add.trans fee.le
  obtain ⟨h⟩ := c.lifetime (z':=⟨y,t⟩) order
    (fun w l => c.old_live stable (past.trans_le l.1) l.2 (r.table funds) old.live)
    past le_rfl (faces u ⟨le_self_add.trans past.le,order⟩) survey.span
  have pay : h.n ≤ 801*r.s.Q := by
    have q := h.elapsed.trans (add_le_add_left fee.ge r.s.high)
    rw [add_assoc] at q
    have right : (h.n:Time)*r.s.low ≤ (534*r.s.Q:Time)*r.s.high := by
      apply (le_of_add_le_add_left q).trans
      rw [oldLag,← mul_assoc,← add_one_mul]
      apply mul_le_mul_of_nonneg_right _ zero_le
      have small : r.s.Q * 533 + 1 ≤ 534*r.s.Q := by omega
      exact_mod_cast small
    apply (Nat.cast_le (α:=Time)).mp
    apply le_of_mul_le_mul_right _ (limits r.s).2.2.1
    apply le_of_mul_le_mul_left _ (show (0:Time)<2 by norm_num)
    calc
      _ ≤ 2*(534*(r.s.Q:Time)*r.s.high) := mul_le_mul_of_nonneg_left right zero_le
      _ = 534*(r.s.Q:Time)*(2*r.s.high) := by ring
      _ ≤ 534*(r.s.Q:Time)*(3*r.s.low) :=
        mul_le_mul_of_nonneg_left (limits r.s).2.2.2.2 zero_le
      _ = _ := by push_cast;ring
  have h₀ := (h.older_role (r.table funds) old).age
  exact h₀.trans (Nat.add_le_add_left (show 768*r.s.Q+h.n ≤ 1569*r.s.Q by omega) _)

/-- Compare the endpoint against an arbitrarily located old writer.
No assumption that it survives at address zero is needed. -/
theorem diffuse {f : ℕ → ℕ} {n : ℕ}
    (near : ∀ i, i+1 < n → f i ≤ f (i+1) + 5 ∧ f (i+1) ≤ f i + 5)
    (i k : ℕ) (hi : i < n) (hk : k < n) : f i ≤ f k + 5*n := by
  have order (l j : ℕ) (small : l ≤ j) (last : j < n) :
      f l ≤ f j + 5*(j-l) ∧ f j ≤ f l + 5*(j-l) := by
    induction j with
    | zero => have : l = 0 := by omega
              simp [this]
    | succ j ih =>
      by_cases e : l = j+1
      · simp [e]
      have step := near j last
      have prev := ih (by omega) (by omega)
      omega
  rcases le_total i k with q|q
  · have := order i k q hk
    omega
  have := order k i q hi
  omega

end
end Gacs.Paper.Frontier.Cradle.Splice

