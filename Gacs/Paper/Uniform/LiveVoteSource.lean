module

public import Gacs.Paper.Uniform.LiveVoteRead

/-! §19.6. Source positions are charged against the true
strip. From the first common capture call through the
last local capture each source supplies the same output.
An earlier entrant into the next round is irrelevant. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Template Frontier Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {z : Sample}
  {w : Trace v z} {r : Fin 3} (b : Funded v z)
  (u : Inputs w r) (d : Table.clean z) (l : Eval.Lane)

include b in
theorem location : inside z.bottom (Eval.target z.bottom l) := by
  have j := Eval.from_space z.bottom z.slots ((machine v).rules calls) (multiplier z.bottom)
    b.paid.1
  have a := (Eval.at_bit j (Table.output (machine v) z).1 l).1
  unfold inside
  omega

include b u d in
theorem signal :
    terminal w (gather z.bottom r) (Eval.target z.bottom l) =
      Eval.expected (Table.output (machine v) z).1 l := by
  have h := settle z.bottom r b.quarter.1
  have g : gather z.bottom r ≤ nextRound z.bottom r := by omega
  let q := w.service r b u _ h.1 g
  have f := Eval.source z (extra m) (feeder (m := m)) (spare v) (multiplier z.bottom)
    q.table q.last b.scalar b.paid.1 d (q.screen b.job) l
  have t := (ordered _ _ r (location b l) b.quarter.1).2.1
  have k := speedLimit r b
  have a : startAt z.bottom (Eval.target z.bottom l) r ≤ gather z.bottom r := by omega
  change tape (read (w.sampled r (min (gather z.bottom r) (gather z.bottom r))
      (Eval.target z.bottom l))) 1 = binaryLetter (Eval.expected (Table.output (machine v) z).1 l) at f
  rw [min_self,Trace.sampled,max_eq_right a] at f
  change decide (tape (read (w.row _ _)) 1 = binaryLetter true) = _
  rw [f]
  cases Eval.expected (Table.output (machine v) z).1 l <;> decide

namespace Continues
variable {T : ℕ} (c : Continues w T) {t : ℕ} {i : ℤ}
  (a : inside z.bottom i)
include c a

theorem steady (lo : gather z.bottom r ≤ t) (hi : t ≤ T)
    (k : count z.bottom i t < origin z.bottom r + Eval.span z.bottom) :
    terminal w t i = terminal w (gather z.bottom r) i := by
  induction t, lo using Nat.le_induction with
  | base => rfl
  | succ t y ih =>
    have j : count z.bottom i t < origin z.bottom r + Eval.span z.bottom := by
      unfold count at *
      omega
    have e := stop z.bottom r i (w.level t i a) (c.age t hi i a (by unfold gather at y;omega)) a y j
    exact (c.fixed hi a e.2.1 e.2.2).trans (ih (by omega) j)

theorem collecting (lo : gather z.bottom r ≤ t) (high : t < gather z.bottom r + z.bottom.Q)
    (b : Funded v z) : openAt w r t i := by
  have last := high.trans_le (beforeGate _ _ b.quarter.1 c.time)
  have h := high.trans (settle _ _ b.quarter.1).2
  have j : count z.bottom i t < origin z.bottom r + Eval.span z.bottom := by
    unfold nextRound at h
    unfold count
    omega
  exact (stop _ _ _ (w.level t i a) (c.age t last i a (by unfold gather at lo;omega)) a lo j).1

end Continues
end
end Gacs.Paper.Uniform.Live.Desk.Wave

