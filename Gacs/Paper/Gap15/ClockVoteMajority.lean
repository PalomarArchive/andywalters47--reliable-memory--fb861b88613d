module

public import Gacs.Paper.Gap15.ClockVoteSource

/-! G · §16.4 → §§19–20. A divided healthy vote cannot be explained by discarding just one run at each site. At least one retained round on each side still disagrees, even with separate choices of discarded round. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15

namespace Ballot
variable {j} {i : ℕ} {d : Bool}

open Uniform.Live

theorem representative (v : Fin 3 → Bool) (bad : Fin 3) :
    ∃ r, r ≠ bad ∧ v r = elect v := by
  have h : ∀ a b c : Bool, ∀ i : Fin 3,
      (0 ≠ i ∧ a = Uniform.Live.majority a b c) ∨ (1 ≠ i ∧ b = Uniform.Live.majority a b c) ∨
      (2 ≠ i ∧ c = Uniform.Live.majority a b c) := by decide
  rcases h (v 0) (v 1) (v 2) bad with v|v|v
  · exact ⟨0,v⟩
  · exact ⟨1,v⟩
  exact ⟨2,v⟩

def disagree (l r : Fin 3 → Bool) :=
  ∀ a b, ∃ i k, i ≠ a ∧ k ≠ b ∧ l i ≠ r k

theorem minority {l r : Fin 3 → Bool} (split : elect l ≠ elect r) : disagree l r := by
  intro a b
  obtain ⟨i,u,h⟩ := representative l a
  obtain ⟨k,v,g⟩ := representative r b
  exact ⟨i,k,u,v,fun e => split (h.symm.trans (e.trans g))⟩

end Ballot
end Stage

end
end Gacs.Paper.Frontier
