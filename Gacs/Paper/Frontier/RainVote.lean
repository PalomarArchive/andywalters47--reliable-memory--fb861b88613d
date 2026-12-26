module

public import Gacs.Paper.Frontier.RainBeat

/-! §§14.8, 19.13 and 19.5. A full pass writes the canonical word to
its own bank. At a local vote only two banks need survive, and the
physical reader can tolerate two later intervals of missing data. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Ballot
open Eleven Twelve Thirteen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open scoped Classical
noncomputable section
set_option maxRecDepth 3600
set_option maxHeartbeats 1100000
variable {s : Level} {b : Bool} {i k t r n z : ℕ} {P : Tower}

variable {u : Fin 3}

open Ribbon RS
theorem bankLimit (u : Fin 3) : Slot.vote u.val < 30 := by unfold Slot.vote;omega

theorem placed (ok : Scale s.plan r) (e : Pass s u b) :
    laidOut s (asleep s b) (fun z => focus (e.tape z)) 0 := by
  intro i h
  have fit := (Header.payable s ok (show Slot.util < 40 by decide)).fit
  have here : i < s.Q := h.trans_le <|
    (Nat.mul_le_mul_right (54*s.P) (show checks s ≤ checks s + 8 by omega)).trans fit
  dsimp only
  rw [below,focus,ite_eq_left (show own Header.prepared by unfold own Header.prepared;omega)]
  exact (e.row.given here (by omega) le_rfl (e.launch i here)).2

theorem fullRun (ok : Scale s.plan r) (e : Pass s u b) :
    (plan s u).Phase (dst u) (fun z => focus (e.tape z)) 0 := by
  intro z span i hi k _
  have paid := Pulse.header (s:=s) ok (bankLimit u)
  rw [Nat.zero_add]
  exact (e.gates z span).result span (Pulse.dedicated paid.toDedicated z) hi k

theorem covered (ok : Scale s.plan r) (e : Pass s u b) :
    wordAt (checks s) (degree s r) (Slot.vote u.val)
      (focus (e.tape (plan s u).duration)) = Ribbon.canonical ok (asleep s b) := by
  have h := writeBack ok (asleep s b) _ ((bankLimit u).trans (by decide : 30 < 40))
    (placed ok e) (fullRun ok e)
  rw [zero_add] at h
  exact h

theorem digits : BankGoal := by
  intro s r ok b u e g k
  have out := congrFun (congrFun (covered ok e) g) k
  change Ribbon.wordAt _ _ _ _ g k =
    (binaryCode (n:=checks s) (t:=4) (degree s r) (header_room s ok)).encode
      (Stripes.split (scalarInput s r (asleep s b)) 0) g k at out
  have spot : RS.width (degree s r) * g.val + k.val = Scalar.index s g.val k.val :=
    congrArg (fun d => d*g.val+k.val) (Height.width s ok)
  rw [Ribbon.labels ok,Ribbon.wordAt,spot] at out
  by_cases h : g.val < checks s
  · rw [ite_eq_left h,focus,ite_eq_left (show own (Live.low (Slot.vote u.val)) by
      unfold own Live.low Slot.box Slot.vote;left;simp;omega)] at out
    simp only [Scalar.rail,decide_eq_false (not_not.mpr h)]
    exact out
  rw [ite_eq_right h,focus,ite_eq_left (show own (Live.high (Slot.vote u.val)) by
    unfold own Live.high Slot.box Slot.vote;left;simp;omega)] at out
  simp only [Scalar.rail,decide_eq_true h]
  exact out

private theorem win (x : Ten.Input View) (d : Bool) (l h : Fin 3) (apart : l ≠ h)
    (a : readAt x l d = b) (c : readAt x h d = b) : Rain.counted x d = b := by
  let p := fun (j : ℕ) => x.center.old.narrow (Slot.box (Slot.vote j) d)
  change p l.val = b at a
  change p h.val = b at c
  change Live.majority (p 0) (p 1) (p 2) = b
  fin_cases l <;> fin_cases h <;> first
  | contradiction
  | simp only at a c; rw [a,c]; cases b <;> simp [Live.majority]

theorem voted : VoteGoal := by
  intro P n r ok b w e
  refine ⟨e.base,?_⟩
  intro g k i diff
  by_contra clean
  apply diff
  obtain ⟨x,a,c,h⟩ := e.kept g k clean
  exact (h.kept _).trans ((Rain.vote _ x _).trans (win x _ _ _ e.apart
    (a.trans (digits ok e.one g k)) (c.trans (digits ok e.two g k))))

end
end Gacs.Paper.Frontier.Cradle.Ballot

