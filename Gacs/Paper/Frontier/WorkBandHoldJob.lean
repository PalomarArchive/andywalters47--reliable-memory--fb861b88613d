module

public import Gacs.Paper.Frontier.WorkBandJobs
public import Gacs.Paper.Frontier.WorkBandConstant

/-! §§8.11, 19–20. Observe the decoder at each pitch's own first crossing. If one call cannot alter the output in the paid interval, the actual value lasts at every sending observation, with arbitrary relative phases. -/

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


open Caller.Field Loading Loading.Recheck
open Live.Parity.Height Live.Recover
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
    (b : Stretch j o lo hi pivot) (on : i < j.s.Q)


def bankTrace (o : ℤ) (lo hi : Time) (base : ℕ) : Parity.Trace :=
  fun z i => (Post.memory j o i (moment a j o lo hi i (base+3*z))).narrow

def untouched (o : ℤ) (lo hi : Time) (i d e k : ℕ) :=
  Caller.Field.fixed a j o lo hi i d e (Caller.Field.pin a j k)

include b on
theorem lateAt {d stop : ℕ} (left : j.s.compute ≤ d) (endAt : stop ≤ j.s.process)
    (range : t ∈ Set.Icc lo hi) (past : d ≤ heightAt j o i t)
    (before : heightAt j o i t < stop)
    (hold : untouched a j o lo hi i d stop k) :
    (Post.memory j o i t).narrow k =
      (Post.memory j o i (moment a j o lo hi i d)).narrow k := by
  have span := past.trans before.le
  have le := beforeAt a j b on left (span.trans endAt) range past
  have right := cross a j b on (left.trans span) endAt
  have hi' : t ≤ moment a j o lo hi i stop := by
    by_contra! bad
    have warm := b.heated on right.date.1 right.date.2 ((left.trans span).trans_eq right.atAge.symm)
    exact before.not_ge (right.atAge.ge.trans (b.strip.monotone on warm.le bad.le range.2))
  exact unchanged a j b on left endAt hold le hi' span

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
