module

public import Gacs.Paper.S17.ScarOpening
public import Gacs.Paper.S17.CutSignal

/-! §14.17, §17.2. Charge possible reverse jumps through the actual thaw counter. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}

/-- An assignment from a discrepancy or a valid directed receipt
installs a full nonzero pin. Otherwise the old timer runs once. -/
theorem pending_or_new (u : Ten.Input (Marked s)) (w : Counter coolTime) :
    let z := exposedPulse u w
    (z.pin.val ≠ 0 ∧ z.keep.val = coolTime) ∨ z = clearPulse (frost u.center w) := by
  have fresh (r z : Bool) : (freshPulse r z).pin.val ≠ 0 ∧ (freshPulse r z).keep.val = coolTime := by
    cases r <;> cases z <;> exact ⟨by decide,rfl⟩
  have forward (r : Bool) (h : receives (rows u) r) :
      let z := sendPulse (frost (u.side r) (loaded coolTime)) r h.2.1
      z.pin.val ≠ 0 ∧ z.keep.val = coolTime := by
    have g := (directed _ _ h.2.1 h.2.2).2
    refine ⟨?_,rfl⟩
    intro eq
    change (transfer ((rows u).side r).frozen r h.2.1).val = 0 at eq
    unfold points at g
    rw [eq] at g
    cases r <;> simp at g
  dsimp only [exposedPulse,emit]
  split_ifs with a b c d l r
  · exact .inl (fresh _ _)
  · exact .inl (fresh _ _)
  · exact .inl (fresh _ _)
  · exact .inl (fresh _ _)
  · exact .inl (forward _ l.1)
  · exact .inl (forward _ r)
  exact .inr rfl

end
end Gacs.Paper.Seventeen
