module

public import Wait.Choose
public import Wait.Joined
public import Vote.Agreed

/-! CLAUDE_1, 23 December 2026. §§19.3–6. If a pass takes its side flags from the decoded side words, a
strike on the middle pass cannot change them: `same_words` already carries both words from pass 0 to pass 2.
And if the three stored copies of each flag agree when the first pass starts, the present reading of the
flags is enough as well, as long as the strike leaves two of the three columns alone. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
open scoped Classical
noncomputable section
set_option maxRecDepth 3800
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}

/-- The flag of each side is a function of the word decoded for that side. -/
def FlagInWord (e : j.RecoveryWindow) (s : Six.Schedule e) : Prop :=
  ∃ flag : Bool → j.U.S → Bool, ∀ r, ∀ p : Record e r, fitsSix e s r p →
    ∀ d, p.vote.pin d = flag d (p.vote.seen d)

theorem FlagInWord.stay {s : Six.Schedule e} (h : FlagInWord e s) : TagsStay e s := by
  obtain ⟨flag,read⟩ := h
  intro _ x y hx hy
  funext d
  rw [read 0 x hx d,read 2 y hy d]
  cases d
  · exact congrArg (flag false) (same_words hx hy 0)
  exact congrArg (flag true) (same_words hx hy 2)

/-- With the present reading: one column of the three may change if the copies agreed at first. -/
theorem stay_of_equal {s : Six.Schedule e}
    (equal : ∀ x : Record e 0, fitsSix e s 0 x → ∀ d, ∃ b,
      x.vote.tagAt d (RelayVote.left j.s.Q) = b ∧ x.vote.tagAt d (RelayVote.mid j.s.Q) = b ∧
      x.vote.tagAt d (RelayVote.right j.s.Q) = b)
    (two : ∀ (x : Record e 0) (y : Record e 2), fitsSix e s 0 x → fitsSix e s 2 y → ∀ d,
      (y.vote.tagAt d (RelayVote.left j.s.Q) = x.vote.tagAt d (RelayVote.left j.s.Q) ∧
        y.vote.tagAt d (RelayVote.mid j.s.Q) = x.vote.tagAt d (RelayVote.mid j.s.Q)) ∨
      (y.vote.tagAt d (RelayVote.left j.s.Q) = x.vote.tagAt d (RelayVote.left j.s.Q) ∧
        y.vote.tagAt d (RelayVote.right j.s.Q) = x.vote.tagAt d (RelayVote.right j.s.Q)) ∨
      (y.vote.tagAt d (RelayVote.mid j.s.Q) = x.vote.tagAt d (RelayVote.mid j.s.Q) ∧
        y.vote.tagAt d (RelayVote.right j.s.Q) = x.vote.tagAt d (RelayVote.right j.s.Q))) :
    TagsStay e s := by
  intro _ x y hx hy
  funext d
  obtain ⟨b,l,m,r⟩ := equal x hx d
  have maj : ∀ a b : Bool, Live.majority a a b = a ∧ Live.majority a b a = a ∧ Live.majority b a a = a := by
    decide
  unfold Shelter.Any.Record.pin
  rcases two x y hx hy d with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  · rw [p,q,l,m,r,(maj b _).1,(maj b b).1]
  · rw [p,q,l,m,r,(maj b _).2.1,(maj b b).1]
  rw [p,q,l,m,r,(maj b _).2.2,(maj b b).1]

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any.FlagInWord.stay
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any.stay_of_equal
