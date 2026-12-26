module

public import Gacs.Paper.Frontier.RelaySpread
public import Gacs.Paper.Frontier.WorkBandGate

/-! §19.3 → §20.4. A real protected segment, with its own clock skew
and stale tape, suffices for the spatial read from one-step execution. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading.Adj
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o : ℤ} {lo hi v t : Time} {pivot i k h : ℕ} {r : Fin 3} {d : Bool}

def laneAt (j : Stage D δ) (o : ℤ) (lane : j.L.S → Bool) (i : ℕ) (t : Time) :=
  lane (j.h (point j o i) t)

def spotted (j : Stage D δ) (o : ℤ) (lo hi : Time) (h : ℕ) (i n : ℕ) (v : Time) :=
  v ∈ Set.Icc lo hi ∧ heightAt j o i v - h = n

/-- Execution of just the named local instruction, not any assertion
that its inputs have the right values. -/
def Performs (j : Stage D δ) (o : ℤ) (lo hi : Time) (h x a : ℕ)
    (tag wire : j.L.S → Bool) :=
  ∀ {i}, i < j.s.Q → ∀ {u t}, lo < u → t ≤ hi → PhysicalRead j.A (point j o i) u t →
    ∀ k < 347*j.s.Q, heightAt j o i u = h+k →
    laneAt j o wire i t =
      actBit (RelayVote.read x (laneAt j o tag) (laneAt j o wire) i u) (laneAt j o wire i u)
        (RelayVote.gate j.s.Q i k x a)

/-- The three reads on the physical passage suffice at every
last read of the 347Q slot. Both clear and struck uses
will carry the very same one-step obligation. -/
def PhysicalGoal : Prop :=
  ∀ {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ} {lo hi : Time}
    {pivot h x a : ℕ} {r : Fin 3} {tag wire : j.L.S → Bool}, x ≠ a →
    Passage j o lo hi pivot r → (∀ i < j.s.Q, heightAt j o i lo + 7000 < h) →
    Performs j o lo hi h x a tag wire →
    ∀ i < j.s.Q, ∀ v ∈ Set.Icc lo hi, heightAt j o i v+1 = h+347*j.s.Q →
    ∃ a b c, spotted j o lo hi h (RelayVote.left j.s.Q)
          (j.s.Q+2*RelayVote.left j.s.Q) a ∧
      spotted j o lo hi h (RelayVote.mid j.s.Q) (2*j.s.Q+4) b ∧
      spotted j o lo hi h (RelayVote.right j.s.Q) (3*j.s.Q-2*RelayVote.right j.s.Q) c ∧
      laneAt j o wire i v =
        Live.majority (laneAt j o tag (RelayVote.left j.s.Q) a)
          (laneAt j o tag (RelayVote.mid j.s.Q) b) (laneAt j o tag (RelayVote.right j.s.Q) c)
end
end Gacs.Paper.Frontier.WorkBand.Loading.Adj
