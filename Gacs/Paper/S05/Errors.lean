module

public import Gacs.Paper.S04.Colonies

/-! Gács §5.4, Definition 5.13 and Example 5.14, p. 47.
The count is by code symbols. A symbol may itself be
a long binary word. -/

@[expose] public section

namespace Gacs.Paper
noncomputable section

variable {S A : Type} [DecidableEq A] {N t β : ℕ}

def differences (v w : Block A N) := Finset.univ.filter (fun i => v i ≠ w i)

def apart (t : ℕ) (v w : Block A N) := (differences v w).card ≤ t

def burst (β t : ℕ) (v w : Block A N) :=
  ∃ base : Fin t → ℕ, ∀ i, v i ≠ w i → ∃ j, base j ≤ i.val ∧ i.val < base j + β

def corrects (φ : BlockCode A S N) (t : ℕ) :=
  ∀ x y, apart t y (φ.encode x) → φ.decode y = x

def correctsBursts (φ : BlockCode A S N) (β t : ℕ) :=
  ∀ x y, burst β t y (φ.encode x) → φ.decode y = x

def compliant (φ : BlockCode A S N) (β t : ℕ) (y : Block A N) :=
  ∃ x, burst β t y (φ.encode x)

/-- A position appears in the difference set exactly when
its two symbols disagree. -/
theorem differs_iff {v w : Block A N} (i : Fin N) :
    i ∈ differences v w ↔ v i ≠ w i := by simp [differences]

/-- A bound on the number of differing symbols is symmetric. -/
theorem apart_symm {v w : Block A N} (h : apart t v w) : apart t w v := by
  have eq : differences w v = differences v w := by
    ext
    rw [differs_iff,differs_iff,ne_comm]
  rwa [apart,eq]

/-- Two words within t symbol changes of one received
word differ from each other at at most 2t symbols. -/
theorem apart_twice {u v w : Block A N} (a : apart t u v) (b : apart t u w) :
    apart (2*t) v w := by
  have sub : differences v w ⊆ differences u v ∪ differences u w := by
    intro i h
    rw [differs_iff] at h
    rw [Finset.mem_union,differs_iff,differs_iff]
    exact or_iff_not_imp_left.mpr fun e e' => h ((not_not.mp e).symm.trans e')
  rw [apart,two_mul]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (add_le_add a b))

/-- A union of t bursts of width at most β covers at
most tβ differing symbols, including when bursts overlap. -/
theorem burst_apart {v w : Block A N} (h : burst β t v w) : apart (t*β) v w := by
  obtain ⟨base,mem⟩ := h
  let ranges := Finset.univ.image (fun z : Fin t × Fin β => base z.1 + z.2.val)
  have sub : (differences v w).image Fin.val ⊆ ranges := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨a,l,r⟩ := mem j ((differs_iff j).mp hj)
    exact Finset.mem_image.mpr ⟨(a,⟨j.val-base a,by omega⟩),Finset.mem_univ _,by simp [l]⟩
  have bound := (Finset.card_le_card sub).trans Finset.card_image_le
  simpa only [apart,Finset.card_image_of_injective _ Fin.val_injective,Finset.card_univ,
    Fintype.card_prod,Fintype.card_fin] using bound

/-- Correcting tβ arbitrary symbols suffices for t bursts
of width β measured in those symbols. -/
theorem corrects_bursts {φ : BlockCode A S N} (h : corrects φ (t*β)) :
    correctsBursts φ β t :=
  fun x y e => h x y (burst_apart e)

/-- The simple tripling code of Example 5.14 corrects one
arbitrary bit replacement. -/
theorem tripling_one : corrects tripling 1 := by
  unfold corrects apart
  decide

end
end Gacs.Paper
