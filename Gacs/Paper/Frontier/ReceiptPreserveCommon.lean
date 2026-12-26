module

public import Gacs.Paper.Frontier.ReceiptPreservePair
public import Gacs.Paper.Frontier.ReceiptRenewReturn

/-! §§18.1–20.7. A second sufficient physical interface for Common. It weakens listening by paying for two groups of stale data positions on a genuine reference codeword. Either silent side needs only the expired-arm test on open watched pitches. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot Loading Loading.Post
namespace Preserve
variable {s : Level} {r : ℕ}
set_option maxRecDepth 2400
open Stage.Pending Reserve.Mouth
variable (goal : Goal) (j : Stage (Assembly.receiver.design goal) goal.val)
    (e : j.Task) {hi cut t : Time} {n i : ℕ} {d h : Bool}
    {base : Fin 2 → ℕ}



def Receipts :=
  ∀ e : j.Task, e.clearWork → Twenty.guarded j.r j.h e.x e.a true →
    ∀ hi, Stretch j e.x (seedAt j.s e.u) hi (j.s.Q/2) →
    e.u ≤ hi → (seedAt j.s e.u)+(lead j.s:Time)*j.s.high ≤ hi → hi ≤ e.v →
    ∃ n cut t base, Agenda j e.x (seedAt j.s e.u) hi n cut ∧ soon goal j e t ∧
      Ready goal j e base ∧ ∀ d, Donors goal j e hi cut t n d

theorem used (seed : Reopen.PreparedAt (Ribbon.receiver305 goal) j e.x (seedAt j.s e.u)) :
    Ready goal j e base :=
  fun i _ hit _ => (seed i (Post.fits (Ribbon.receiver305 goal).scale hit)).1

theorem silent (seed : Reopen.PreparedAt (Ribbon.receiver305 goal) j e.x (seedAt j.s e.u))
    (dormant : ∀ i, watched j i → ∀ ⦃w u t⦄, Post.Read j e.x (seedAt j.s e.u) hi i w u t → t ≤ cut →
      (Post.offer j.s (Post.port j e.x i u) d).age.isSome = true →
        heightAt j e.x i u + Live.quiet j.s ≤ Live.margin j.s) :
    Silent goal j e hi cut d := by
  intro i seen
  have on : i < j.s.Q := by
    rcases seen with ⟨h,ok⟩ | ⟨r,rfl⟩
    · exact Post.fits (Ribbon.receiver305 goal).scale ok
    exact pitchFits (Ribbon.receiver305 goal) j r
  have size : 1024*j.s.Q ≤ Live.margin j.s := Nat.mul_le_mul_right _ (Ribbon.room1024 goal)
  have old := (seed i on).2 d
  have q : 3*j.s.Q + Live.quiet j.s ≤ Live.margin j.s := by unfold Live.quiet;omega
  exact ⟨(Nat.add_le_add_right old _).trans q,dormant i seen⟩

end Preserve

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

