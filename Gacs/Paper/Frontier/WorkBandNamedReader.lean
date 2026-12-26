module

public import Gacs.Paper.Frontier.WorkBandReadChain
public import Gacs.Paper.Frontier.Receiver

/-! §§11.6, 19.1, 19.5. On the fixed receiver, each physical argument bit at each send is the normalized word from the staggered Compute capture. This allows arbitrary grades of input corruption. Correct interpretation as a neighbour letter still requires a delivery theorem. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Cycle
open Stage.Pending Loading


open Live.Parity.Height Live.Recover
open scoped Control
variable {installed : Literal (Receiver.plan 305) 128} {g : Goal} {K : ℕ}
    (a : Assembly.Sized g K installed) {δ : ℝ} (j : Stage a.design δ)
    (b : Stretch j o lo hi pivot)

include b in
theorem actualWord {c : ℕ → ℕ → Time} (obs : Serving.Dates j o lo hi c)
    (r y : Fin 3) (i : Fin (wordLength j.s)) (range : t ∈ Set.Icc lo hi)
    (early : sendAge j.s r ≤ heightAt j o i.val t)
    (before : heightAt j o i.val t < resetAge j.s r) :
    (Post.memory j o i.val t).narrow (argumentAddr y).val =
      Ribbon.normalized (a.headerWidth j.n) (sourceRail y)
        (Serving.snap j o c j.s.compute) i := by
  have out := sendCorrected a j (Serving.fullDeck b) obs r y i (jobSpan a j r y).1
    (jobDates a j b.room r y).2.2 range early before
  unfold Ribbon.normalized at out ⊢
  rw [Legal.prior a j b obs r y] at out
  exact out

variable (goal : Goal) (j : Stage (Assembly.receiver.design goal) goal.val)

theorem receiverWords (b : Stretch j o lo hi pivot) :
    ∃ c, Serving.Dates j o lo hi c ∧
      ∀ (r y : Fin 3) (i : Fin (wordLength j.s)) (t : Time), t ∈ Set.Icc lo hi →
      sendAge j.s r ≤ heightAt j o i.val t → heightAt j o i.val t < resetAge j.s r →
      (Post.memory j o i.val t).narrow (argumentAddr y).val =
        Ribbon.normalized ((Ribbon.receiver305 goal).headerWidth j.n) (sourceRail y)
          (Serving.snap j o c j.s.compute) i := by
  obtain ⟨c,obs⟩ := Serving.actualDates b
  exact ⟨c,obs,fun r y i _ => actualWord (Ribbon.receiver305 goal) j b obs r y i⟩

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
