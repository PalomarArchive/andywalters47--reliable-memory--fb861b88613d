module

public import Gacs.Paper.Gap15.ClockBank

/-! G · §16.4 → §20.2. The lower clean and ordinary-motion conditions for physical charge on both arms. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)



/-- This guard concerns lower damage alone. No age, path or switch
locations are supplied. -/
def watched (o : ℤ) (a b : Time) :=
  ∀ x t, ¬ j.fresh a t → t ≤ b → resident j.r j.h o ⟨x,t⟩ → Gap15.viewed j.A x t

/-- The excluded events are a live activation, an adjustment on a
frozen cell, or a contact with one of the two boundary ages. -/
def uninterrupted (o : ℤ) (a b : Time) :=
  ∀ x t, ¬ j.fresh a t → t ≤ b → resident j.r j.h o ⟨x,t⟩ → calm (headAt j.r j.h ⟨x,t⟩) →
    ∀ w, switch j.h x w → Seven.nextSwitch j.h x w t →
      interior (headAt j.r j.h ⟨x,w⟩)


end Stage

end
end Gacs.Paper.Frontier
