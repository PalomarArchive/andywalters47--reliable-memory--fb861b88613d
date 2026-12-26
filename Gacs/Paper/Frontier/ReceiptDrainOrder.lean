module

public import Gacs.Paper.Frontier.ReceiptDrainForm

/-! §18.1. Derive both causal alternatives solely from the two old ordering conditions and the local obligation to withhold new posts. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Live.Mail Live.Mail.Drain
namespace ClearLine
variable {s : Level} {S D : Type} {A : Scene s S D} {lo hi u v t : Time}
  {axis : ℤ → ℤ} {takeAt : ℤ → S → Option Token}
  {p : Token} {q i : ℤ}

variable {k l : Bool} {f : Live.Field} {z : ℤ} {c : Ten.Input Card} {x : Lane}

theorem coastTurn (ok : scopedRow q x) (rear : joinedRow q x (i-1)) (_fore : joinedRow q x i) :
    Turn q i x (coast q x i) := by
  constructor
  · intro p hold
    rw [coast] at hold
    cases m : x i with
    | none =>
      rw [m] at hold
      dsimp only at hold
      split at hold
      · exact .inl hold
      contradiction
    | some z =>
      rw [m] at hold
      dsimp only at hold
      split at hold
      · exact .inl hold
      next wait =>
        cases Option.some.inj hold
        right
        refine ⟨rfl,?_⟩
        rcases (ok m).coming.eq_or_lt with stopped|mobile
        · right
          refine ⟨stopped,fun no => wait ⟨?_,.inr stopped⟩⟩
          intro z h;rw [no] at h;contradiction
        have ready : Drain.ready q i x := by
          intro d hd
          rcases rear _ _ hd (by simpa using m) with pair|last
          · have h := pair.range
            omega
          omega
        exact .inl ⟨mobile,fun order => wait ⟨ready,.inl order⟩⟩
  intro p rearAt addr
  have ready : Drain.ready q i x := by
    intro d hd
    rw [rearAt] at hd
    exact Option.some.inj hd ▸ addr
  unfold coast
  cases m : x i with
  | none =>
    rw [ite_eq_left ready]
    exact ⟨p,rearAt,.inl rfl⟩
  | some b =>
    dsimp only
    split
    · exact ⟨p,rearAt,.inl rfl⟩
    next stay =>
      refine ⟨b,rfl,?_⟩
      rcases rear p b rearAt (by simpa using m) with (same|later)|last
      · exact .inl same.symm
      · exact .inr (by omega)
      exact (stay ⟨ready,.inr (by omega)⟩).elim

theorem packed {y : Option Token} (left : ∀ p, y = some p → Live.Mail.within s p.home)
    (right : ∀ p, coast s.Q x i = some p → Live.Mail.within s p.home)
    (old : showAt s k l y = showAt s k l (coast s.Q x i)) :
    y = coast s.Q x i := by
  cases m : y <;> cases n : coast s.Q x i
  · rfl
  · simp [m,n,showAt] at old
  · simp [m,n,showAt] at old
  have compareEq := packet_eq (k:=k) (l:=l) (right _ n) (left _ m)
  simp only [m,n,showAt,Option.map_some,Option.some.injEq] at old
  rw [old,identical] at compareEq
  exact congrArg _ (of_decide_eq_true compareEq.symm)

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
