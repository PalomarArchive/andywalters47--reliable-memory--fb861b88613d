module

public import Gacs.Paper.Frontier.WorkBandReaderBit

/-! §19.5 → §20.2. The three timed decoding jobs between each pair of round markers are enough for the actual argument taps. The input is tied only on used source bits and the output only on the send interval. -/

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


open Caller.Field Loading
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

/-- Physical facts required of one run of the terminal. The arguments need
not coexist at a single time and each job can clobber all other scratch. -/
def jobsAt (o : ℤ) (lo hi : Time) (r : Fin 3) :=
  ∀ y, ∃ (x : Parity.Trace) (k : ℕ), tied a j o lo hi y (x k) ∧
    playsReader j.s y x k ∧
    ∀ i : Fin (wordLength j.s), ∀ w ∈ Set.Icc lo hi,
      sendAge j.s r ≤ heightAt j o i.val w → heightAt j o i.val w < resetAge j.s r →
        (Post.memory j o i.val w).narrow (argumentAddr y).val =
          x (k+jobCost j.s) i.val (argumentAddr y).val

theorem feedJob (run : jobsAt a j o lo hi r) :
    bareArguments j o lo hi r (bareMachine a j o lo hi) := by
  intro i _ small w date early late l y
  let q : Fin (wordLength j.s) := ⟨i,Nat.lt_succ_of_le small⟩
  obtain ⟨x,k,link,plays,kept⟩ := run y
  exact (kept q w date early late).trans (readerBit a j y plays link q)

theorem useJob (b : Stretch j o lo hi pivot) (run : jobsAt a j o lo hi r) :
    Feeds j o lo hi r (atMachine a j o lo hi) := by
  have bound : (links j).base+3*(links j).word < j.s.Q :=
    (cost (sized a) j.n (atMachine a j o lo hi)).1
  have fee := (b.period r).earlyStart
  apply inletAt a j (b.passage r) fee (dressed a j (b.passage r) fee (by omega) (feedJob a j run)
    ((b.passage r).painted (ink_on a j)) fun d => atCopy a j b (ink_on a j) r d _ (actualDoor a j b d))
  intro d i hit
  exact atCopy a j b (by omega : i < j.s.Q) r d _ (actualDoor a j b d)

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
