module

public import Gacs.Paper.Gap15.RimAge
public import Gacs.Paper.Frontier.CallerTrace

/-! §19.11 → §20.2. On an ordinary strip with an early start, a wrong scalar Hold bit requires one particular broadcast selecting Wipe or two wrong physical contributions to the scheduled local tally. -/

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
variable {o : ℤ} {i : ℕ} {q : Time}

def trouble (x : ℤ) (u b : Time) (bit wanted : Bool) :=
  ∃ c d r t, Origin a j x u b c d r t ∧ failure a j x c r bit wanted

def failed (o : ℤ) (u b : Time) (out : j.U.S) (base : Fin 2 → ℕ) :=
  ∃ (g : Scalar.Symbols j.s) (k : Scalar.Bits j.s a.degree),
    let i := offset j.s g k
    let y := Nineteen.place j.s o i
    ¬Hits base i ∧ trouble a j y u b (Scalar.rail j.s g) (Ribbon.symbols j.s a.scale out g k)

theorem above (strip : j.RimStrip o u b m) (time : u+j.s.high ≤ b)
    (high : ¬j.belowAt o m b) (on : i < j.s.Q) :
    Live.Caller.due j.s ≤ ageAt j (Nineteen.place j.s o i) b := by
  have ab : u ≤ b := le_self_add.trans time
  have first := Nat.lt_of_succ_lt strip.inside.2
  have dist := pitch_distance (s:=j.s) (n:=j.s.Q) (strip.rows b ⟨ab,le_rfl⟩).2.1
    on m first (by omega) (by omega)
  have after : j.s.growing ≤ (stateRow j.r j.h o b i).age.val := by
    unfold belowAt Level.U Level.stop at high
    omega
  exact (dueDate a j).2.le.trans after

variable (e : j.Pending)
end
end Gacs.Paper.Frontier.Caller

