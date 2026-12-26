module

public import Gacs.Paper.Gap15.ClockDoomExpiry

/-! G · §16.4 → §20.2. In an ordinary aligned row the centre is at least as old as either flank. -/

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
namespace Doom

open Seventeen.Locus
variable {j}


theorem crest (row : members j.r j.h o v) (on : k < j.s.Q) :
    (stateRow j.r j.h o v k).age.val ≤ (stateRow j.r j.h o v (j.s.Q/2)).age.val := by
  let f := stateRow j.r j.h o v
  have addr (i : ℕ) (hi : i < j.s.Q) : (f i).addr.val = (i:ℤ) := raw (own row hi)
  have put {i d : ℕ} (h : common (f i) (f d)) (li : i < j.s.Q) (ld : d < j.s.Q)
      (hi : |(d:ℤ)-center j.s| < |(i:ℤ)-center j.s|) : (f i).age.val ≤ (f d).age.val := by
    rcases h with h|h
    · have far := h.1
      unfold Thirteen.ahead centerDist at far
      rw [addr _ li,addr _ ld] at far
      exact False.elim (lt_asymm hi far)
    exact h.2.1
  obtain l|r := le_total k (j.s.Q/2)
  · induction l using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i h ih =>
      have next := lt_of_le_of_lt h (half_in j.s)
      exact le_trans (put (row.2.1.2 i next) on next (by
        unfold center;rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega)];omega)) (ih next)
  induction k, r using Nat.le_induction with
  | base => exact le_rfl
  | succ i h ih =>
    have prior := Nat.lt_of_succ_lt on
    have backwards : common (f (i+1)) (f i) := (row.2.1.2 i on).symm
    exact le_trans (put backwards on prior (by
      unfold center;rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega)];omega)) (ih prior)
end Doom


end Stage

end
end Gacs.Paper.Frontier
