module

public import Gacs.Paper.Uniform.BootCountdown

/-! I → 19.5. Every occupied address within Interpr and
My-rules gets exactly the corresponding symbol of the common
program. There is no free address or externally given text on
that part of the tape. This does not load the remaining
parameter directory, argument or walls. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Boot
open Nine Twelve Frontier
open scoped Classical Eval
noncomputable section

variable (v : Writer)
def front := Process.startText (v.rules calls) ++ Nine.rules.write (v.rules calls)
theorem front_size : (front v).length = P v + N v := List.length_append

private theorem firstPart (i : ℕ) (l : 1 ≤ i) (u : i ≤ P v) :
    (front v)[i-1]? = some (digit i (P v) (N v / 2^((i-1)/2))) := by
  have b : i-1 < (Process.startText (v.rules calls)).length := by
    change i-1 < P v
    omega
  rw [front,List.getElem?_append_left b]
  have j : P v = p (N v) := by rw [P,Process.startText,prefix_size]; rfl
  rw [j]
  exact header_digit (N v) i l (u.trans_eq j)

private theorem secondPart (i : ℕ) (l : P v < i) (u : i ≤ P v + N v) :
    (front v)[i-1]? = some (Nine.bitAt (Nine.rules.write (v.rules calls)) (i - (1+P v))) := by
  rw [front,List.getElem?_append_right (show P v ≤ i-1 by omega),Nine.bitAt]
  have k : i-(1+P v) < (Nine.rules.write (v.rules calls)).length := by
    change _ < N v
    omega
  change (Nine.rules.write (v.rules calls))[i-1-P v]? = _
  rw [Nat.sub_sub,List.getElem?_eq_getElem k]; rfl

theorem prefix_center (x : Sample) : prefixed x.blur = prefixed x :=
  congrArg asNat (unchanged x (cutoff x 2) (cutoff x 1) (Nat.sub_le _ _)).symm

theorem reply_center (x : Sample) : value x.blur = value x :=
  congrArg asNat (unchanged x (cutoff x 0) x.slots.utility le_rfl).symm

variable {α : Type} [Fintype α] {a : Table.Program α} {r : Higher} {x : Sample}
  (w : Sequence a r x) (c : Suffix)
  (size : 1 + P (actual a r) + N (actual a r) < x.s.Q)
  (position : 1 ≤ ordinal x ∧ ordinal x ≤ P (actual a r) + N (actual a r))
include w size position

theorem supplied_letter :
    (feed α c).symbol x.blur =
      ((front (actual a r))[ordinal x-1]?).map binaryLetter := by
  obtain ⟨n,p⟩ := w.final size
  change letter α c x.blur = _
  rw [letter,centered,prefix_center,reply_center,n,p]
  change (if ordinal x = 0 then none else if ordinal x ≤ _ then
    some (binaryLetter (digit (ordinal x) _ (current α x))) else
    if ordinal x ≤ _ then _ else _) = _
  rw [ite_eq_right (by omega)]
  by_cases j : ordinal x ≤ P (actual a r)
  · rw [ite_eq_left j,w.digit size (by omega),firstPart _ _ position.1 j]
    rfl
  rw [ite_eq_right j,ite_eq_left position.2,w.response,
    secondPart _ _ (by omega) position.2,Option.map_some]
  cases Nine.bitAt _ _ <;> rfl

end
end Gacs.Paper.Uniform.Template.Boot
