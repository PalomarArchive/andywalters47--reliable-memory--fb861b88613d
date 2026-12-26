module

public import Gacs.Paper.Uniform.LiveSystematic
public import Gacs.Paper.Uniform.LiveLocalBroad

/-! §§18–19. The broad systematic passes use two independent
pointwise copies or fills. In particular they never overwrite
the two inner transport pairs, even at a change of stage. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access Seventeen Desk Desk.Wave Frontier Twenty
open Desk.Wave.LocalCopy
open scoped Classical Template.Eval
noncomputable section

theorem reserved (z : Need) : Bare (wires z).wide := by
  have clean : Bare ({} : Orders) := ⟨rfl,fun _ _ => rfl⟩
  change Bare (ribbon z)
  unfold ribbon
  dsimp only
  split
  · exact clean
  next h =>
    have away : ∀ j, z.output.slot ≠ Slot.inner j := by
      intro b e
      cases b
      · exact h (.inl e)
      exact h (.inr e)
    split
    · exact (clean.write away false (.copy (none,low z.input.slot))).write away true
        (.copy (none,high z.input.slot))
    split
    · exact (clean.write away false (.fill false)).write away true (.fill false)
    exact clean

theorem noExtra {p : Plan} (codec : p.codec = wires) :
    ∀ z, Bare (p.codec z).wide := by rw [codec];exact reserved

theorem cleanCopy (u : Need) (r : u.scope.number ≤ 2) (a : u.output.slot < Slot.inner false) :
    (wires u).wide = ({} : Orders).pair u.output.slot none u.input.slot := by
  have e : u.output.slot < Slot.inner true := a.trans (by decide)
  simp only [wires,ribbon,ite_eq_right (not_or.mpr ⟨a.ne,e.ne⟩),r,ite_true]

theorem noCodingOnCopy (p : Plan) (l : Option Leg) :
    ((((Live.copy l).pending.map p.codec).getD {}).wide) = {} := rfl

end
end Gacs.Paper.Uniform.Live.Systematic
