module

public import Gacs.Paper.Frontier.WorkBandWitness

/-! §19.5. Only two adjacent-colony bits matter. Each is used at a single pitch, in the centre argument. The slots of every other observed latch may be different. -/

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

namespace Loading
open Systematic
variable {c : Live.Visit} {d k h : ℕ}

theorem adjOnly (g : Geometry) (k : ℕ) (p : Pins) (adj : Bool → Bool)
    (good : ∀ d : Bool, k%g.word = g.stem+1+d.toNat → p.adj d = adj d) :
    g.tap k p = g.tap k {p with adj := adj} := by
  unfold Geometry.tap
  dsimp only
  split
  · rfl
  split
  next h => exact good false h.2
  split
  next h => exact good true h.2
  rfl

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Caller.Field
variable (b : Passage j o lo hi pivot r) (on : i < j.s.Q)
include b on
theorem sideRead (fee : launchRoom j o lo r) (l side value : Bool) (range : w ∈ Set.Icc lo hi)
    (load : sendAge j.s r ≤ heightAt j o i w) (stop : heightAt j o i w < resetAge j.s r)
    (seen : receivesAt j o lo hi i r side value) :
    (getPins j o i w l).adj side = value := by
  obtain ⟨u,t,lu,tw,act,day,born,old⟩ := copy a j b on fee side range load stop
  have h := seen lu (tw.trans range.2) act day born
  cases side <;> exact old.trans h

end Loading

end
end Gacs.Paper.Frontier.WorkBand
