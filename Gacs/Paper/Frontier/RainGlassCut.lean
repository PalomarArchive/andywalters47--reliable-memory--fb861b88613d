module

public import Gacs.Paper.Frontier.RainGlassCutGoal

/-! Every cut is an actual advancing call. Its first-entrance property compares physical dates without synchronized clocks. -/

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

theorem cut : CutGoal := by
  intro g K a δ j o b u v₀ row i site k start stop
  have h := enter a j row i site k start stop
  have first : Enter (a:=a) j o u v₀ i k (face (a:=a) j o u v₀ i k) := by
    unfold face
    rw [dite_eq_left h];exact h.choose_spec
  refine ⟨first,?_⟩
  obtain ⟨t,e,act⟩ := reach (a:=a) row site start stop
  have eq : face (a:=a) j o u v₀ i k = t := by
    rcases lt_trichotomy (face (a:=a) j o u v₀ i k) t with lt|eq|gt
    · exact False.elim ((e.2.2.2 _ ⟨first.1.le,lt⟩).ne first.2.2.1)
    · exact eq
    exact False.elim ((first.2.2.2 _ ⟨e.1.le,gt⟩).ne e.2.2.1)
  exact eq.symm ▸ act

theorem extent (s : Level) (l : Fin 3) :
    Rain.base s ≤ Rain.turn s l ∧ Rain.turn s l + 512*s.Q ≤ Rain.base s + 1600*s.Q := by
  have claim := Nat.mul_le_mul_right (Rain.width s) (show l.val+1 ≤ 3 from l.isLt)
  rw [Nat.succ_mul] at claim
  unfold Rain.turn Rain.width
  unfold Rain.width at claim
  omega

theorem atOrBefore
    (edge : Enter (a:=a) j o u v₀ i k w) (here : t ∈ Set.Icc u v₀)
    (past : k ≤ tickAt j (pitch j o i) t) : w ≤ t := by
  exact le_of_not_gt (fun e => (edge.2.2.2 t ⟨here.1,e⟩).not_ge past)

theorem earlier (row : Studio j o u v₀ b) (site : i < j.s.Q)
    (edge : Enter (a:=a) j o u v₀ i k w) (here : t ∈ Set.Icc u v₀)
    (past : tickAt j (pitch j o i) t < k) : t < w := by
  by_contra! h
  have e := ordered a j row i site w t edge.1.le h here.2
  rw [edge.2.2.1] at e
  exact past.not_ge e

end
end Gacs.Paper.Frontier.Cradle.Glass



