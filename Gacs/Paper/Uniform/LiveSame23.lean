module

public import Gacs.Paper.Uniform.LiveLane23

/-! The address comparison of a call reaches only its mail rack, and a
nonmember call never opens the receiver. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Deck23
open Twelve
open scoped Classical
noncomputable section

variable (s : Level) (codec : Need → Rows) (cfg : Config) (v : Ten.Input View)

theorem same_narrow (last adv same : Bool) :
    (issueWith codec s cfg v last adv same).mail.narrow =
      (issueWith codec s cfg v last adv).mail.narrow := rfl

theorem same_latch (last adv same : Bool) :
    (issueWith codec s cfg v last adv same).mail.latch =
      (issueWith codec s cfg v last adv).mail.latch := rfl

theorem issue_none (last adv same : Bool) (h : v.center.head.member = false) :
    issueWith codec s cfg v last adv same = rawIssue codec s cfg v last adv same :=
  Seal23.patch_cold _ _ _ _ _ _ _ _ (by simp [Seal23.hot,h])

theorem stage_none (h : v.center.head.member = false) :
    stage s v = lanesOf s (ports v View.card) {} := by
  simp only [stage,h,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  rfl

end
end Gacs.Paper.Uniform.Live.Deck23
