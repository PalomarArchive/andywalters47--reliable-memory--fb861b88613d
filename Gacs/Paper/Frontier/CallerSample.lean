module

public import Gacs.Paper.Frontier.CallerSteady

/-! §§13.3,19.1. Recover one synchronous logical instruction from all real observations over the three ages. Every addressed bit comes from the last effective center call or an actual unchanged coordinate. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Live.Parity
open Live.Caller (outcome)
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Stage.Ballot (ageAt sourceAt)
open Fifteen
variable {x : ℤ} {u b t w z : Time}
open Stage
open Live.Caller.Last (slot firing valid provides)
variable {o : ℤ} {i : ℕ} {l : Fin 3} {bit : Bool}
namespace Field
variable {start finish : ℕ} {q v d r : Time}
variable (ray : Survey a j o u b m)
open Live.Caller.PulseIO (opening ops)
open Live.Parity.Pulse
variable {f : ℕ → Orders} {k : ℕ}
open Live.Caller.PulseIO (phase)
open Live.Caller.Last (row hasSlot)
variable {z₀ : ℕ}
variable (pass : Beat a j o u b n f) (on : i < j.s.Q)

include pass on
theorem lastQuiet (ok : own k) :
    fixed a j o u b i (n+2) (n+3) (pin a j k) := by
  intro q v date fine call lo hi
  have e := pass.fire i on k ok q v date fine call (by omega) hi
  rw [ite_eq_right (by omega : clockAt a j o i q ≠ n+1)] at e
  exact e

include ray
theorem act :
    snap a j o u b (n+3) i k = actBit (Parity.source (snap a j o u b n) i)
      (snap a j o u b n i k) ((f i).action k) := by
  obtain ⟨first,last⟩ := pass.due
  by_cases off : (f i).action k = .keep
  · rw [off,actBit]
    by_cases ok : own k
    · simp only [snap,ite_eq_left ok]
      exact endValue a j ray on first last (by omega) (spare a j pass on ok off)
    simp only [snap,ite_eq_right ok]
  obtain ⟨ok,sense⟩ := (pass.safe i on).2 k off
  have middle : Field.due j.s (n+2) := ⟨first.1.trans (by omega),(by omega : n+2 ≤ n+3).trans last.2⟩
  have copy := endValue a j ray on middle last (by omega) (lastQuiet a j pass on ok)
  obtain ⟨date,_,q,lo,call,old⟩ := entry a j ray on middle
  have actual := pass.fire i on k ok q _ lo date.2 call (by omega) (by omega)
  have eq : clockAt a j o i q = n+1 := by omega
  rw [ite_eq_left eq] at actual
  have through : snap a j o u b (n+3) i k =
      plane a j o (moment a j o u b i (n+2)) i k := by
    rw [snap,ite_eq_left ok]
    exact copy
  rw [through,actual]
  exact Pulse.depends sense off (operand a j ray pass on
    ⟨lo.le,call.before.le.trans date.2⟩ eq) _ _

end Field

end
end Gacs.Paper.Frontier.Caller

