module

public import Gacs.Paper.Uniform.LiveVoteSource

/-! §§19.6–7. A real broadcast of the six lower decision
lanes. After a single clean round they reach all members.
The last-age vote can occur later at each address. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.Continues
open Nine Twelve Template Frontier Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {z : Sample}
  {w : Trace v z} {r : Fin 3} {T : ℕ} (c : Continues w T)
  (b : Funded v z) (u : Inputs w r) (d : Table.clean z)

include c b u d

def delivery (l : Eval.Lane) :
    Eval.Sweep z.bottom.Q (T - gather z.bottom r) (Eval.target z.bottom l)
      (Eval.expected (Table.output (machine v) z).1 l)
      (fun j i => bank w (gather z.bottom r + j) i (r,l)) where
  puts j i := openAt w r (gather z.bottom r + j) i
  dates := id
  order := monotone_id
  deadline := by
    have f := beforeGate _ r b.quarter.1 c.time
    change z.bottom.Q ≤ _
    omega
  source := location b l
  retained i a j e no := c.idle (by omega : gather z.bottom r+j < T) a r l no
  write i a j e yes := by
    have f : gather z.bottom r + j < T := by omega
    have g := c.outward f a r l yes
    refine g.trans ?_
    split
    next h =>
      subst i
      have y := block _ r _ (w.level _ _ a) (c.age _ f _ a (by unfold gather;omega)) yes
      exact (c.steady a (Nat.le_add_right _ _) f.le y).trans (signal b u d l)
    rfl
  paid j e i a :=
    ⟨j,le_rfl,Nat.lt_succ_self _,c.collecting a (Nat.le_add_right _ j)
      (Nat.add_lt_add_left e _) b⟩

theorem field {i : ℤ} (a : inside z.bottom i) (l : Eval.Lane) :
    bank w T i (r,l) = Eval.expected (Table.output (machine v) z).1 l := by
  have e := (c.delivery b u d l).all i a
  have k := beforeGate _ r b.quarter.1 c.time
  rw [Nat.add_sub_cancel' (by omega : gather z.bottom r ≤ T)] at e
  exact e

omit u in
theorem elected (bad : Fin 3) (votes : ∀ j, j ≠ bad → Inputs w j)
    {i : ℤ} (a : inside z.bottom i) :
    Eval.decision (bank w T i) = Eval.marked (Table.output (machine v) z).1 :=
  Eval.counted _ _ bad (fun j h l => c.field b (votes j h) d a l)

end
end Gacs.Paper.Uniform.Live.Desk.Wave.Continues

