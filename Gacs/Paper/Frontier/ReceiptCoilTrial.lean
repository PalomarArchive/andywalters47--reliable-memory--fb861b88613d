module

public import Gacs.Paper.Frontier.ReceiptCoilTrialChoice

/-! §19.4. Charge the physical renewals only up to one surviving test. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
open Loading
namespace Coil
open Channel hiding hollow
set_option maxRecDepth 3200
open Loading.Post in
theorem timelyIfFresh {s : Level} {n : ℕ} {v : Ten.Input View}
    (h : legalAt s n v.center.old.latch)
    (ready : ∀ d, Post.fresh s v d → permitted s n v.center.head.age (offer s v d)) :
    legalAt s n (snapshot s v) := by
  apply stablePacking
  unfold hear
  split
  · exact h
  next active =>
    have on : v.center.old.latch.receiving = true := by
      cases p : v.center.old.latch.receiving
      · simp [p] at active
      rfl
    dsimp only
    split
    · intro e;contradiction
    intro _ d
    by_cases changeAt : Post.fresh s v d
    · exact heardStep _ _ (h on d) (ready d changeAt)
    have old : ((offer s v d).age.isSome && (offer s v d).age !=
        (v.center.old.latch.port d).age) = false :=
      Bool.eq_false_iff.mpr (by
        intro yes
        apply changeAt
        simpa only [Bool.and_eq_true,bne_iff_ne,Post.fresh] using yes)
    simp only [stableAt,Heard.accept,old,Bool.false_eq_true,ite_false]
    exact h on d

#print axioms trial

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

