module

public import Gacs.Paper.S14.Free

/-! The immediate consequence for unit bodies,
and the exact entry into the remaining obstruction
argument for nonunit body size. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob)

variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S}
    {x : ℤ} {a : Time} (F : S → Actor s)

/-- With unit bodies no right overlap exists.
A visible left donor, the two indicated local rule
projections, the robust computation checks and the
printed clean rectangle ensure occupation in J.
Neither the donor's strength nor Dying matters here. -/
theorem unit_creation (one : M.B = 1) (clean : M.L.vacancy.vac ∉ M.L.bad)
    (letter : ∀ z, M.L.present z ↔ (F z).kind ≠ .vac)
    (rule : vacantRule F M) (out : issues F true M)
    (p : passed M h) (r : rightConstant h) (f : finiteSwitches h)
    (clear : creationClear M h x a)
    (source : ∀ b, a < b → b ≤ a+36*M.P.upper → seenLetter M.L (h (x-M.B) b)) :
    ∃ b, a < b ∧ b ≤ a+36*M.P.upper ∧ M.L.present (h x b) := by
  have sep : ∀ b, separated M.L.vacancy M.B (atTime h b) :=
    fun _ _ _ _ _ _ => by omega
  rcases creation_or_blocker F clean letter rule out p r f sep clear source with q|z
  · exact q
  obtain ⟨_,_,_,_,_,_,_⟩ := z
  omega

/-- At each instant the right overlap can be at
only one position. This does not imply that this
position is unchanged at different times. -/
theorem unique_obstacle {w : Config ℤ S} {y z : ℤ}
    (sep : separated M.L.vacancy M.B w)
    (u : x < y) (v : y < x+M.B) (a : M.L.present (w y))
    (p : x < z) (q : z < x+M.B) (b : M.L.present (w z)) : y = z := by
  have t := sep y z a b
  have r := sep z y b a
  omega

/-- With 14.4 as printed the left neighbor's
offer matching the current strength exactly is never
enough for the nongerm test. -/
theorem left_tie (u : Ten.Input (Actor s))
    (k : (intended u false).strength = u.center.kind.strength) :
    ¬nonGermLess u false := by
  intro z
  have g := z.1
  simp [stronger,k] at g

end
end Gacs.Paper.Fourteen
