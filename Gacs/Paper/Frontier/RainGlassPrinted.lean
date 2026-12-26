module

public import Gacs.Paper.Frontier.RainGlassStorage

/-! A last physical tally writes the correct rail if any two complete passes have the required alignment. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}
open Splice
variable {b : Bool} {u v₀ w : Time} {r : ℕ}
open Ribbon RS
variable {l : Fin 3} {z : ℕ}

private theorem twoAt (x : Ten.Input View) (d : Bool) (l m : Fin 3) (apart : l ≠ m)
    (same : ∀ h : Fin 3, h = l ∨ h = m → Ballot.readAt x h d = b) :
    Rain.counted x d = b := by
  have left := same l (Or.inl rfl)
  have right := same m (Or.inr rfl)
  let p := fun w => x.center.old.narrow (Slot.box (Slot.vote w) d)
  change p l.val = b at left
  change p m.val = b at right
  change Live.majority (p 0) (p 1) (p 2) = b
  fin_cases l <;> fin_cases m <;> first
  | contradiction
  | simp only at left right; rw [left,right]; cases b <;> simp [Live.majority]

theorem printed : PrintedGoal := by
  intro g K a δ j o b u v₀ row pair h k
  let i := Scalar.index j.s h.val k.val
  let d := Scalar.rail j.s h
  have site : i < j.s.Q := Scalar.inside a.scale h k
  have after : Rain.base j.s < finishAge j.s := by unfold finishAge;omega
  obtain ⟨turn,q,first,event,age⟩ := cut a j row i site (finishAge j.s) after le_rfl
  refine ⟨turn,?_⟩
  have high : tickAt j (pitch j o i) q < finishAge j.s := by omega
  have early : Rain.verdict j.s ≤ tickAt j (pitch j o i) q := by
    unfold Rain.verdict Rain.width
    unfold finishAge at age
    omega
  obtain ⟨_,old,out⟩ := tally a j row i site q _ first.le turn.2.1 event early high
  obtain ⟨l,m,apart,one,two⟩ := pair
  change tapeAt (a:=a) j o i (face (a:=a) j o u v₀ i (finishAge j.s))
    (Slot.box Slot.util d) = _
  rw [out,Rain.vote]
  apply twoAt _ _ _ _ apart
  intro c use
  have good : fine (a:=a) j o u v₀ c := use.elim (fun e => e.symm ▸ one) (fun e => e.symm ▸ two)
  have flow := storage a j row i site c q ⟨first.le,event.before.le.trans turn.2.1⟩ early high
  rw [Ballot.readAt,old]
  exact (Ballot.saved (s:=j.s) a.scale flow d).trans (rail a j row c good h k)

end
end Gacs.Paper.Frontier.Cradle.Glass

