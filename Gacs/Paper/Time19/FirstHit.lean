module

public import Gacs.Paper.Time19.ChaseGoal

/-! Make every tie at one physical date without consulting later dates. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Lift21
open scoped Classical Control
noncomputable section

variable {α : Type} {P Q : ℕ → α → Prop} {k l : ℕ} {a b : α}

structure FirstHit (P : ℕ → α → Prop) (k : ℕ) (a : α) : Prop where
  now : P k a
  minimal : ∀ l b, P l b → k ≤ l
  pick : ∀ h : ∃ z, P k z, a = h.choose

theorem firstHit (good : ∃ k a, P k a) : ∃ k a, FirstHit P k a := by
  have e := Nat.find_spec good
  exact ⟨_,e.choose,e.choose_spec,fun _ y h => Nat.find_min' good ⟨y,h⟩,fun _ => rfl⟩

theorem FirstHit.unique (h : FirstHit P k a) (v : FirstHit P l b) :
    k = l ∧ a = b := by
  have eq := le_antisymm (h.minimal _ _ v.now) (v.minimal _ _ h.now)
  subst l
  have e : ∃ z, P k z := ⟨_,h.now⟩
  exact ⟨rfl,(h.pick e).trans (v.pick e).symm⟩

theorem FirstHit.transfer (h : FirstHit P k a)
    (same : ∀ l ≤ k, ∀ z, P l z ↔ Q l z) : FirstHit Q k a := by
  refine ⟨(same k le_rfl a).mp h.now,?_,?_⟩
  · intro l b p
    rcases le_total k l with f|f
    · exact f
    exact h.minimal _ b ((same l f b).mpr p)
  have eq : Q k = P k := funext fun z => propext (same _ le_rfl z).symm
  rw [eq]
  exact h.pick

end
end Gacs.Paper.Frontier.Time19.Chase
