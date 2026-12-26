module

public import Gacs.Paper.S17.Relight.GuardEnds

/-! §17.2. If all pitches have member kind and the links hold, all addresses are forced. No comparison against a surviving origin is needed. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15

/-- Ordinary links add one to the address, split links to its
residue. Membership makes the two identical, so a whole line
of Q such cells leaves room for exactly one starting address. -/
theorem memberAddresses {s : Level} {c : ℕ → Cell s}
    (d : domain true c s.Q) (m : ∀ k < s.Q, regularMember (c k)) :
    ∀ k < s.Q, (c k).addr.val = (k:ℤ) := by
  intro k on
  have id (n : ℕ) (g : n < s.Q) : index (c n).toHead = (c n).addr.val :=
    Int.emod_eq_of_lt (m n g).2.1 (m n g).2.2
  have sum (n : ℕ) (g : n < s.Q) : (c n).addr.val = (c 0).addr.val+(n:ℤ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h : (c (n+1)).addr.val = (c n).addr.val+1 := by
        rcases (d.2 n g).2.2.1 with a|b
        · exact a.2.1
        rw [← id (n+1) g,← id n (by omega)]
        exact b.address
      rw [h,ih (by omega)]
      omega
  have last := sum (s.Q-1) (by omega)
  have lo := (m 0 (by omega)).2.1
  have hi := (m (s.Q-1) (by omega)).2.2
  have here := sum k on
  omega
end Stage

end
end Gacs.Paper.Frontier
