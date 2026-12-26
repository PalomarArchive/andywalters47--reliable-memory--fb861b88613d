module

public import Gacs.Paper.S14.Arrival

/-! The inward sweep of both endpoint addresses.
The guard interval can begin late in a history.
Two upper dwell times are charged for each send. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (a : Reading s S D)

def stepsTo (i : ℤ) (j : Bool) :=
  if j then ((a.e true).val-i).toNat else (i-(a.e false).val).toNat

def measured := a.start + after (fees a) (report a.e).val

variable {a} (k : Computing a) {t : Time} {i : ℤ}

/-- The signed next address in direction j lies
inside the interval until the endpoint is reached.
Each movement saves one remaining send. -/
theorem step_to (j : Bool) (l : i ∈ block a) (h : i ≠ (a.e j).val) :
    i+sign j ∈ block a ∧ stepsTo a i j = stepsTo a (i+sign j) j + 1 := by
  cases j <;> simp [block,stepsTo,sign] at l h ⊢ <;> omega

include k

/-- At distance at most n from an end, n+1
opportunities suffice to receive the address of
that end from arbitrary initial reports. -/
theorem acquire (j : Bool) (l : i ∈ block a) (n : ℕ) (h : stepsTo a i j ≤ n)
    (t₀ : a.start+after (fees a) (n+1) ≤ t) (t₁ : t ≤ a.stop) :
    (output a i t).ends j = a.e j := by
  induction n generalizing i t with
  | zero =>
    have d : i = (a.e j).val := by
      cases j <;> simp [block,stepsTo] at l h ⊢ <;> omega
    subst i
    apply end_reports k j l _ t₁
    simpa [after] using t₀
  | succ n ih =>
    rw [after_succ,← add_assoc] at t₀
    by_cases d : i = (a.e j).val
    · subst i
      exact end_reports k j l ((add_le_add_left le_self_add _).trans t₀) t₁
    obtain ⟨g,f⟩ := step_to j l d
    obtain ⟨v,z,vt,_,eq⟩ := end_inward k j l g le_self_add t₀ t₁
    exact eq.trans (ih g (by omega) vt z.2)

/-- After two upper periods per site of the germ,
both marked addresses and the count computed from
them are exact everywhere, without any initial
agreement of marked ends. -/
theorem census (l : i ∈ block a) (t₀ : measured a ≤ t) (t₁ : t ≤ a.stop) :
    (output a i t).ends = a.e ∧
    ((report (output a i t).ends).val:ℤ) = population a.e := by
  have e : (output a i t).ends = a.e := by
    funext j
    have z := (reported a.e k.cover).1
    unfold population measureSize at z
    have b : stepsTo a i j+1 ≤ (report a.e).val := by
      cases j <;> simp [block,stepsTo] at l ⊢ <;> omega
    exact acquire k j l (stepsTo a i j) le_rfl
      ((add_le_add_right (after_mono b) _).trans t₀) t₁
  exact ⟨e,by rw [e]; exact (reported a.e k.cover).1⟩

end
end Gacs.Paper.Fourteen
