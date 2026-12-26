module

public import Gacs.Paper.S21.Losses

/-! #4861. The end of the proof may spend q times each loss for the read,
the drops through n, and persistence. The cover keeps its old strict time
bound. The coefficient is uniform over the entire interval 0 < ε ≤ u². -/

@[expose] public section

namespace Gacs.Paper.SelfOrg
open Eleven

def StartupExit : Prop :=
  ∀ (c : ℝ) (f : Layout), 1 < c → Ready f →
    let u := limit c f
    ∀ ε : ℝ, 0 < ε → ε ≤ u^2 →
      let q := ε / u^2
      0 < q ∧ q ≤ 1 ∧ q*u^2 = ε ∧
      ∀ n : ℕ, q * loss f u 0 + (∑ j ∈ Finset.range n, q * loss f u j) +
        q * loss f u n ≤ (2*constant c f/u) * ε

end Gacs.Paper.SelfOrg
