module

public import Gacs.Paper.Frontier.Bridge23
public import Gacs.Paper.Frontier.Hush23
public import Gacs.Paper.Frontier.ReceiptBothLanes

/-! CLAUDE_1, 24 December 2026. §18. **The two facts of `Single` (Ports/Span.lean) on the installed mail**, with its names spelled out. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Sample23
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Stage Stage.Ballot Road23 Loading
open Cradle.Glass
set_option maxRecDepth 4600
set_option maxHeartbeats 800000

variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}

theorem single_word {k mine : Bool} {o y : ℤ} {c gap m n : ℕ} {L H l : Time} {call : Time → Time → Prop}
    (at' : y = o + (if k then 1 else -1) * (((j.s.Q:ℤ)+c)*(j.s.B:ℤ)+gap)) (r : Arm a j k mine o c gap L H) (pos : 0 < Uniform.Live.margin j.s)
    (small : gap < j.s.B) (cQ : c < j.s.Q)
    (send : ∀ t ∈ Set.Icc L H, members j.r j.h o t ∧ ∀ i < j.s.Q, Uniform.Live.safe j.s (some (stateRow j.r j.h o t i).age.val) = true)
    (land : ∀ t ∈ Set.Icc L H, members j.r j.h y t)
    (tests : ∀ i < 2*j.s.Q+c, ∀ t ∈ Set.Icc L H, guard j.M j.h ((span j.s k mine o c gap).site i) t true)
    (young : ∀ i < j.s.Q, ∀ t ∈ Set.Icc L H, heightAt j y i t < j.s.process) (hm : m < j.s.Q) (cell : Cell a j (point j y m) n L H call)
    (dl : l ∈ Set.Icc L H) (after : n < heightAt j y m l) (late : L+((3*j.s.Q : ℕ):Time)*(2*j.s.high) ≤ l)
    (long : ∀ t ∈ Set.Icc L H, n+4096*j.s.Q ≤ heightAt j y m t → l+((200*j.s.Q : ℕ):Time)*j.s.high ≤ t) {b : Bool}
    (seam : ∀ t ∈ Set.Icc L H, b = decide ((c = 0 ∧ gap = 0) ∧ rowHue j o t = rowHue j y t)) :
    ((Post.memory j y m H).latch.port (!k)).adj = b ∧ ∃ s ∈ Set.Icc L H, ∀ lane,
      Post.digit j y m H (!k) lane = (Post.memory j o m s).narrow (Slot.box Slot.util lane) := by
  subst at'
  exact r.word pos small cQ (fun t ht => (send t ht).1.cohort) (fun i on t ht => (send t ht).2 i on) (fun t ht => (land t ht).cohort) tests young hm
    cell dl after late long seam

theorem single_silent {e : j.Task} {i n : ℕ} {L H : Time} {call : Time → Time → Prop} (c : Cell a j (point j e.x i) n L H call) (on : i < j.s.Q) (d : Bool)
    (row : ∀ t ∈ Set.Icc L H, members j.r j.h e.x t)
    (guards : ∀ x, e.x-2*(j.s.next.B:ℤ) ≤ x → x < e.x+3*(j.s.next.B:ℤ) → ∀ t ∈ Set.Icc L H, guard j.M j.h x t true)
    (wait : ∀ u ∈ Set.Icc L H, heightAt j e.x i u+1 = n+4096*j.s.Q → L+((7*j.s.Q : ℕ):Time)*j.s.high < u)
    (none : ∀ t ∈ Set.Icc L H, ∀ o, Ten.nearSide j.s.next.B e.x d o → ¬Loud j o t) :
    (∀ lane, Post.digit j e.x i H d lane = false) ∧ ((Post.memory j e.x i H).latch.port d).adj = false := by
  have q : 210 ≤ j.s.Q := (stages j.s).1
  have h := c.silent on d (fun t ht => by exact_mod_cast (placed a j (row t ht).cohort on).2) (fun x sx => guards x sx.1 sx.2) (fun u du z => by
    refine lt_of_le_of_lt ?_ (wait u du z)
    change L+6*(j.s.Q:Time)*j.s.high+j.s.high ≤ _
    have q' : (1:ℝ) ≤ j.s.Q := by exact_mod_cast (by omega : 1 ≤ j.s.Q)
    have p := mul_le_mul_of_nonneg_right q' (NNReal.coe_nonneg j.s.high)
    rify; nlinarith only [p]) none
  refine ⟨fun lane => ?_,congrArg Seal23.Pair.adj h⟩
  cases lane
  · exact congrArg Seal23.Pair.lo h
  exact congrArg Seal23.Pair.hi h

#print axioms single_word
#print axioms single_silent
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Sample23
