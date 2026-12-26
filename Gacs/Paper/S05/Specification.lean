module

public import Gacs.Paper.S05.Complex

/-! Gács Definitions 3.4 and 4.25 in the argument on
pp. 46–47. Each level-one input occupies a standard
alphabet letter. The equality conclusion is needed only for
fully specified input, including arbitrary binary messages.
See GENESIS board #3995. -/

@[expose] public section

namespace Gacs.Paper
open Gacs.Strong (Word)
noncomputable section

variable {T : ℕ → Type} (H : Hierarchy T)

def letters : ∀ k, Word (trackSize H 2 k) → StringOf (size H k)
  | 0 => fun w _ => standard w
  | k+1 => fun w i =>
    let p := (finProdFinEquiv (m := H.Q k) (n := size H k)).symm i
    letters k (splitWord w p.1) p.2

def fieldSpec (k : ℕ) (u v : Word (trackSize H 2 k)) :=
  specifies (letters H k u) (letters H k v)

/-- Reading the aggregate as successive standard symbols
respects the same block order as Definition 4.9. -/
theorem letters_split (k : ℕ) (w : Word (trackSize H 2 (k+1)))
    (i : Fin (H.Q k)) (j : Fin (size H k)) :
    letters H (k+1) w (finProdFinEquiv (i,j)) =
      letters H k (splitWord w i) j := by
  simp only [letters,Equiv.symm_apply_apply]

/-- These standard symbols determine every bit of the word. -/
theorem letters_injective (k : ℕ) : Function.Injective (letters H k) := by
  induction k with
  | zero =>
    intro u v eq
    exact standard.injective (congrFun eq ⟨0,Nat.one_pos⟩)
  | succ k ih =>
    intro u v eq
    have e : splitWord (Q := H.Q k) (q := trackSize H 2 k) u = splitWord v := by
      funext i
      apply ih
      funext j
      rw [← letters_split,← letters_split,eq]
    exact (concat_split _).symm.trans ((congrArg concat e).trans (concat_split _))

def specifiedInput (ρ : ℤ → Word 2) := ∀ x, standard (ρ x) ≠ .star

/-- Concatenating arbitrary fixed input segments at higher
levels cannot introduce a don't-care symbol. -/
theorem no_stars {ρ : ℤ → Word 2} (clear : specifiedInput ρ)
    (k : ℕ) (z : ℤ) (i : Fin (size H k)) :
    letters H k (payload H ρ k z) i ≠ .star := by
  induction k generalizing z with
  | zero => exact clear z
  | succ k ih =>
    change Fin (H.Q k * size H k) at i
    obtain ⟨⟨a,j⟩,rfl⟩ := finProdFinEquiv.surjective i
    rw [letters_split,payload_next,split_concat]
    exact ih _ _

/-- In the fully specified case the specification relation
used by trickle-down really does force equality at all levels. -/
theorem specified_forces {ρ : ℤ → Word 2} (clear : specifiedInput ρ)
    (k : ℕ) (z : ℤ) (v : Word (trackSize H 2 k))
    (h : fieldSpec H k (payload H ρ k z) v) : v = payload H ρ k z := by
  apply letters_injective H k
  exact funext fun i => h i (no_stars H clear k z i)

/-- Encoding bit false by 0 and true by 1 meets this condition
for every infinite binary input. -/
theorem binary_specified (ρ : ℤ → Bool) :
    specifiedInput (fun x => standard.symm (if ρ x then .one else .zero)) := by
  intro x
  simp only [Equiv.apply_symm_apply]
  split <;> decide

end
end Gacs.Paper
