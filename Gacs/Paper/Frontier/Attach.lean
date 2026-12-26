module

public import Gacs.Paper.Frontier.Project
public import Gacs.Paper.Control.Tables

/-! Bind the generalized output lemmas to both physical and simulated alphabets, including unordered legal-step witnesses. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

open Strong (Word Triple)
open Seven (MarkedRule Det Rand attach)
open Control (D S)
variable {s : Level} {k : ℕ}

namespace Tower
variable (p : Tower) (n : ℕ)

theorem observed (v : (p.floor n).S) :
    Fourteen.seenLetter (p.floor n).L v ↔
      Fourteen.seenLetter (Control.alphabet (p.lev n)) (p.cell n v) :=
  and_congr (p.present n v) (not_congr (p.latent_iff n v))

/-- Interpretation commutes with the §10 latent-side mask on
every layer, including damaged base letters. -/
theorem ports (i : Ten.Input (p.floor n).S) :
    Fourteen.ports (Control.alphabet (p.lev n)) (p.take n i) =
      p.take n (Fourteen.ports (p.floor n).L i) := by
  refine input_eq rfl ?_ ?_
  · funext j
    by_cases e : Fourteen.seenLetter (p.floor n).L (i.side j)
    · have g := (p.observed n _).mp e
      simp only [Fourteen.ports,take,mapInput,ite_eq_left e]
      exact ite_eq_left g
    have g := mt (p.observed n _).mpr e
    simp only [Fourteen.ports,take,mapInput,ite_eq_right e]
    exact (ite_eq_right g).trans (p.peeks n).symm
  · funext j
    exact if_congr (and_congr (p.present n i.center).symm (p.observed n (i.side j)).symm) rfl rfl

theorem follow (w : Config ℤ (p.floor n).S) (x : ℤ) (v : (p.floor n).S)
    (h : Ten.produced (p.floor n).L (p.floor n).Tr (p.inputs n w x) v) :
    Control.Follows (p.take n (Fourteen.ports (p.floor n).L (p.inputs n w x)))
      (p.cell n v).2 := by
  rw [← p.ports]
  exact p.physical n w x v h

/-- Even an artificial legal-step witness has a real control
write with identical center and sides. At the physical bottom we
must restore the true flags before consulting the controller.
An occupied contact bit can only be added. -/
theorem legal_write (i : Ten.Input (p.floor n).S) (v : (p.floor n).S)
    (h : Ten.produced (p.floor n).L (p.floor n).Tr i v) :
    ∃ k : Ten.Input (p.floor n).S, k.center = i.center ∧ k.side = i.side ∧
      (∀ j, i.adjacent j = true → (p.cell n i.center).2.core.val.color = (p.cell n (i.side j)).2.core.val.color →
        k.adjacent j = true) ∧
      (n ≠ 0 → k = i) ∧
      Control.Follows (p.take n (Fourteen.ports (p.floor n).L k)) (p.cell n v).2 := by
  let k : Ten.Input (p.floor n).S := if n = 0 then { i with
    adjacent := fun j => decide (Control.fits True (p.cell n i.center) (p.cell n (i.side j))) } else i
  have l : Ten.produced (p.floor n).L (p.floor n).Tr k v := by
    unfold k
    split
    · subst n
      exact h
    exact h
  have d : n = 0 → ∀ j, k.adjacent j = decide (Control.fits True (p.cell n k.center) (p.cell n (k.side j))) := by
    intro f j
    rw [show k = _ from ite_eq_left f]
  obtain ⟨a,g⟩ := p.applied n k v l d
  refine ⟨k,?_,?_,?_,fun m => ite_eq_right m,?_⟩
  · unfold k; split <;> rfl
  · unfold k; split <;> rfl
  · intro j u c; unfold k; split
    · exact decide_eq_true (.inr c)
    exact u
  rw [← p.ports,g]
  exact Control.with_result _ _

end Tower

end
end Gacs.Paper.Frontier
