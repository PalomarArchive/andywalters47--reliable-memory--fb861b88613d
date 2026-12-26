module

public import Gacs.Paper.Frontier.Back23Trace

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Back23
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Access Stage Stage.Ballot
open WorkBand WorkBand.Cycle WorkBand.Cycle.MailTime
open WorkBand.Loading WorkBand.Loading.Post
open scoped Classical
noncomputable section
set_option maxRecDepth 4700
set_option maxHeartbeats 1200000
variable {g : Gacs.Paper.Frontier.Goal} {K : ℕ}
    {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)} {δ : ℝ} {j : Stage a.design δ}

variable {s : Level} {X x y m n : ℤ} {d l p : Bool}
  {e : j.Task} {q u v w : Time} {i : ℕ}

theorem Wide.price (W : Wide e q) : reserveAt j q (3*j.s.Q) = q := by
  have eq : ((3*j.s.Q:ℕ):Time)*(2*j.M.P.upper) = six j := by
    unfold six
    push_cast
    ring
  rw [reserveAt,eq,tsub_add_cancel_of_le W.lead]

/-- A true landing marker in a receiver's real rack pays for a physical end.
The time q can be the input time to any final sample. -/
theorem backwards : Goal := by
  intro g K a δ j e q d i W valid role place on
  have spot : At j.s e.x d true (point j e.x i) (addr j (point j e.x i) q) := by
    rw [place]
    exact receiver valid
  have live : (data j (point j e.x i) q).kind.live := by rw [role];decide
  exact W.trace (3*j.s.Q) spot W.price.le le_rfl live on (rank_lt spot.valid)

#print axioms backwards
end
end Gacs.Paper.Frontier.Cradle.Glass.Back23
