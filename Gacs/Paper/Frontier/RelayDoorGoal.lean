module

public import Gacs.Paper.Frontier.RelayInstall

/-! §19.3. Sufficient and directly checkable input to the final read.
Require a stable majority on the three sampled tags. No hardware
initialization or vote output is an assumption. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading.Adj
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot

def trio (q : ℕ) (test : ℕ → Bool → Prop) (value : Bool) :=
  ∃ l c r, test (RelayVote.left q) l ∧ test (RelayVote.mid q) c ∧
    test (RelayVote.right q) r ∧ Live.majority l c r = value

def held (j : Stage D δ) (o : ℤ) (lo hi : Time) (d : Bool) (i : ℕ) (value : Bool) :=
  ∀ t ∈ Set.Icc lo hi, j.s.compute ≤ heightAt j o i t →
    ((Caller.bank D.toTower j.n (j.h (point j o i) t)).latch.port d).adj = value

/-- The voted row of one side carries `value` at pitch `i`, from the first pass until Process. -/
def rowHeld (j : Stage D δ) (o : ℤ) (lo hi : Time) (d : Bool) (i : ℕ) (value : Bool) :=
  ∀ t ∈ Set.Icc lo hi, j.s.compute + Eval.unit j.s ≤ heightAt j o i t →
    heightAt j o i t + 1 < j.s.process →
    (Caller.bank D.toTower j.n (j.h (point j o i) t)).narrow (rowRail d) = value

def DoorGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi : Time} {pivot : ℕ}
    {r : Fin 3} {d value : Bool},
    Passage j o lo hi pivot r →
    (∀ i < j.s.Q, heightAt j o i lo + 7000 < slotStart j.s r d) →
    trio j.s.Q (rowHeld j o lo hi d) value →
    ∀ i < j.s.Q, ∀ t ∈ Set.Icc lo hi,
      heightAt j o i t+1 = slotStart j.s r d+347*j.s.Q →
      laneAt j o (wire a j d) i t = value

end
end Gacs.Paper.Frontier.WorkBand.Loading.Adj