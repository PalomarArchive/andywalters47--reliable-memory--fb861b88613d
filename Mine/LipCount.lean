module

public import Mine.LongInput
public import Gacs.Paper.S17.Relight.LastingMark

/-! §17.2. What a low march countdown says about the reads before it. A member whose countdown stands at
64 or less was, at the read that produced it, unmarked, free to step and one count higher. If the next
read keeps that countdown low, it was also not short of support on either side. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.LipCount
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Control
open scoped Classical ENNReal
noncomputable section
variable {s : Level} {i i' : Ten.Input (Control.S s)} {z z' : Control.D s}

/-- A countdown of 64 or less came from an unmarked, free read one count higher. -/
theorem before (step : Control.Follows i z) (here : i.center.2.kind = .member)
    (now : z.kind = .member) (young : (cells i).center.age.val < s.U-1)
    (low : z.marchWait.val ≤ 64) :
    (cells i).center.frozen.val = 0 ∧ mayMarch (cells i) ∧
      i.center.2.marchWait.val = z.marchWait.val+1 := by
  have old : i.center.2.kind.live := by rw [here]; trivial
  have live : z.kind.live := by rw [now]; trivial
  have stay : Control.continuing i (Control.change i) := ⟨old,step.kind ▸ live⟩
  have mark : (cells i).center.frozen.val = 0 := by
    by_contra no
    have := Lasting.paused step here now no
    omega
  obtain ⟨w,rfl⟩ := step.on live.1
  rw [put_march] at low ⊢
  have form : (if Control.continuing i (Control.change i) then
    if Control.ending i then loaded p₁ else Control.marchClock i
    else Control.startMarch (Control.change i).kind).val ≤ 64 := low
  change _ ∧ _ ∧ _ = (if Control.continuing i (Control.change i) then
    if Control.ending i then loaded p₁ else Control.marchClock i
    else Control.startMarch (Control.change i).kind).val+1
  have nocut : ¬atCut i := fun c => by
    have e : (cells i).center.age.val = s.U-1 := c
    omega
  have full : p₁ = 132 := rfl
  have top : (loaded p₁).val = 132 := rfl
  have half : (halfway).val = 65 := rfl
  have mid : pause = 65 := rfl
  rw [ite_eq_left stay,ite_eq_right (fun e => nocut e.1),Control.march_member i here,
    ite_eq_right (fun e => nocut e.1)] at form ⊢
  rw [Control.movement,Control.marchStep_eq] at form ⊢
  have free : mayMarch (cells i) := by
    by_contra no
    have := (bypass (cells i) i.center.2.marchWait no).2
    omega
  refine ⟨mark,free,?_⟩
  have form' : (waitStep true i.center.2.marchWait).2.val ≤ 64 := by
    simpa only [shoulderMarch,resumed,free,not_true_eq_false,and_false,ite_false,march] using form
  have goal' : (waitStep true i.center.2.marchWait).2.val+1 = i.center.2.marchWait.val := by
    generalize i.center.2.marchWait = w at form' ⊢
    have pos : w.val ≠ 0 := by
      intro zero
      simp only [waitStep,zero] at form'
      simp at form'
      omega
    simp only [waitStep] at form' ⊢
    split_ifs at form' ⊢ <;> simp at form' ⊢ <;> omega
  simpa only [shoulderMarch,resumed,free,not_true_eq_false,and_false,ite_false,march] using goal'.symm

/-- Two calls in a row at a low countdown: the first was not short of support on either side. -/
theorem supported (step : Control.Follows i z) (here : i.center.2.kind = .member)
    (now : z.kind = .member) (unmarked : z.repair.frozen.val = 0) (j : Bool) : ¬lacks i j := by
  have live : z.kind.live := by rw [now]; trivial
  have w := step.freeze here live
  intro short
  have side : lackSide i ≠ none := by
    intro none
    unfold lackSide at none
    split_ifs at none with a b
    cases j <;> contradiction
  rw [w] at unmarked
  obtain ⟨r,eq⟩ := Option.ne_none_iff_exists'.mp side
  rw [eq] at unmarked
  have far : (farMark r).val ≠ 0 := by
    have h := farMark_height r
    intro zero
    unfold Fourteen.height at h
    rw [zero] at h
    exact absurd h (by decide)
  unfold propped at unmarked
  dsimp only at unmarked
  split_ifs at unmarked with n
  · exact far unmarked
  exact n unmarked
end
end Gacs.Paper.Frontier.Stage.LipCount
#print axioms Gacs.Paper.Frontier.Stage.LipCount.before
#print axioms Gacs.Paper.Frontier.Stage.LipCount.supported
