module

public import Gacs.Paper.Control.Step

/-! §§14.2, 19.13. Birth at a vacant site preserves the ordinary
tick change and the controller's default direction. No vote has
yet run. Only the head color varies with the issuer. -/

@[expose] public section

namespace Gacs.Paper.Control.Natal
open Twelve Thirteen Fourteen

def print (s : Level) (b : Bool) : D s :=
  let x : Cell s := {(blankData s).core.val with kind := .latent, color := b}
  {blankData s with core := ⟨x,trivial⟩, tick := true, dir := true}

def HeadGoal : Prop :=
  ∀ {s : Level} (i : Ten.Input (S s)), i.center = vac s →
    Fourteen.birth (requests i) → update i = print s (birthColor i)

end Gacs.Paper.Control.Natal
