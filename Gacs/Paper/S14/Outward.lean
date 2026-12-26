module

public import Gacs.Paper.S14.Held

/-! The outward 14.12–13 wave. When the endpoint
reports have become correct, the center computes
with them. Its final Dominant bit matters, with no
claim about that bit's distribution here. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {a : Reading s S D}
    (k : Computing a) {u t : Time} {i : ℤ}

def agreeAt (a : Reading s S D) (i : ℤ) (t : Time) :=
  (output a i t).dir = shorter a.e ∧
  (output a i t).dominant = (output a (center s) (measured a + fees a)).dominant

def chosen (a : Reading s S D) :=
  ∀ v ∈ Set.Icc (measured a) a.stop,
    a.choose (output a (center s) v) ∧ ¬takeCoin (output a (center s) v)

variable (c : chosen a)
include k c

/-- A stable center after the inward sweep
gives the correct direction after one extra
opportunity. All its later bits equal the one
on display at that date. -/
theorem center_result (t₀ : measured a + fees a ≤ t)
    (t₁ : t ≤ a.stop) : agreeAt a (center s) t := by
  have d : a.start ≤ measured a := le_self_add
  have l : center s ∈ block a := k.cover
  obtain ⟨v,z,j,_,_,r,_⟩ := pass_recent k l d t₀ t₁
  have m : a.M.P.upper ≤ fees a := by rw [fees,two_mul]; exact le_self_add
  have n := held_coin k d (fun u h => (c u h).2) (add_le_add_right m _) t₀ t₁
  have w := central_dir _ _ (k.phase _ l _ z) (k.address _ l _ z) (c v ⟨j,z.2⟩).1
  exact ⟨r.trans (w.trans (congrArg shorter (census k l j z.2).1)),n⟩

/-- At every site less than n steps from the
center, n more opportunities propagate both
the shorter-end choice and the central coin. -/
theorem send_out (l : i ∈ block a) (n : ℕ) (d : |i-center s| < (n:ℤ))
    (t₀ : measured a + after (fees a) n ≤ t)
    (t₁ : t ≤ a.stop) : agreeAt a i t := by
  induction n generalizing i t with
  | zero => exact False.elim (d.not_ge (abs_nonneg _))
  | succ n ih =>
    rw [after_succ,← add_assoc] at t₀
    by_cases m : i = center s
    · subst i
      exact center_result k c ((add_le_add_left le_self_add _).trans t₀) t₁
    have h := k.cover
    have e : ∃ j : Bool, (if j then center s < i else i < center s) ∧
        i+sign (!j) ∈ block a ∧ |i+sign (!j)-center s| < (n:ℤ) := by
      rw [abs_lt] at d
      unfold coversCenter at h
      simp only [block,Set.mem_Icc] at l ⊢
      rcases lt_or_gt_of_ne m with f|f
      · exact ⟨false,f,by simp [sign]; omega,by rw [abs_lt]; simp [sign]; omega⟩
      · exact ⟨true,f,by simp [sign]; omega,by rw [abs_lt]; simp [sign]; omega⟩
    obtain ⟨j,m',z',e'⟩ := e
    have p : a.start ≤ measured a + after (fees a) n :=
      (show a.start ≤ measured a from le_self_add).trans le_self_add
    obtain ⟨v,g,g',_,y₁,y₂⟩ := bits_outward k j l z' m' p t₀ t₁
    have r := ih z' e' g' g.2
    exact ⟨y₁.trans r.1,y₂.trans r.2⟩

/-- For N actual sites, four N upper periods pay
for both sweeps, through and including the terminal
actions. The direction, bit, translated count and
the two endpoints all agree everywhere. -/
theorem agreement (l : i ∈ block a)
    (pay : a.start + 4*(report a.e).val*a.M.P.upper ≤ t)
    (t₁ : t ≤ a.stop) :
    agreeAt a i t ∧ (output a i t).ends = a.e ∧
      ((report (output a i t).ends).val:ℤ) = population a.e := by
  have e : measured a + after (fees a) (report a.e).val ≤ t := by
    convert pay using 1
    unfold measured after fees
    ring
  exact ⟨send_out k c l _ (shorter_than _ k.cover i l) e t₁,
    census k l (le_self_add.trans e) t₁⟩

end
end Gacs.Paper.Fourteen
