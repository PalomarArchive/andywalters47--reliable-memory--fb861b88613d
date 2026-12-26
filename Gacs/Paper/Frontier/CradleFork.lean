module

public import Gacs.Paper.Frontier.CradleForkGoal

/-! §16.1. Carry a real source all the way to the sampled member, retaining its type and residual age if it pre-dates conversion. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}

open Nineteen

theorem price (h : Locus.Holding A x u v)
    (short : v+s.high ≤ u+(512*s.Q:Time)*s.high) : h.n ≤ 768*s.Q := by
  have pay := le_of_add_le_add_left (h.elapsed.trans short)
  apply (Nat.cast_le (α:=Time)).mp
  apply le_of_mul_le_mul_right _ (limits s).2.2.1
  apply le_of_mul_le_mul_left _ (show (0:Time) < 2 by norm_num)
  calc
    _ ≤ 2*(512*(s.Q:Time)*s.high) := mul_le_mul_of_nonneg_left pay zero_le
    _ = 512*(s.Q:Time)*(2*s.high) := by ring
    _ ≤ 512*(s.Q:Time)*(3*s.low) := mul_le_mul_of_nonneg_left (limits s).2.2.2.2 zero_le
    _ = _ := by push_cast;ring

theorem fork : ForkGoal := by
  intro p δ r o a u b i funds site row g past now room
  have first : a ≤ b := le_self_add.trans (past.le.trans now)
  have stamped := r.at_stamp funds site row g.dry g.old first g.span
  have scan := strip_scan (r:=r.r) (c:=r.c) (M:=r.M)
    rfl rfl rfl rfl r.ground g.dry g.old g.span
  obtain ⟨k,old⟩ := rooted (r.protocol funds) r.clearClock r.orders scan stamped first g.span
  have near := k.inside g.span
  have root := (scan k.old.x near).short k.dates.2
  refine ⟨k.old,k.length,k.trace,paid_route k g.span,k.dates,?_⟩
  rcases le_total k.old.t u with l|l
  · exact Or.inl ⟨k.old.t,⟨k.dates.1,l⟩,k.mem⟩
  have h := initial_segment root (r.table funds) old k.mem past l
  have seen := r.see g near (t:=u) (le_self_add.trans past.le) now
  have terminal := r.see g near k.dates.1 k.dates.2
  by_cases member : (atCell r.A ⟨k.old.x,u⟩).kind = .member
  · have res := h.current root (r.table funds) past le_rfl terminal seen member
    exact Or.inl ⟨u,⟨le_self_add.trans past.le,le_rfl⟩,res.1⟩
  obtain ⟨calls⟩ := h.history root past le_rfl seen (k.dates.2.trans g.span)
  have budget := price calls ((add_le_add_left k.dates.2 _).trans room)
  right
  refine ⟨h,calls.prior_role (r.table funds) member k.mem.2,
    h.colony root (r.table funds) past le_rfl terminal,
    h.2.2 u ⟨le_rfl,l⟩,member,?_⟩
  exact (calls.old (r.table funds) member k.mem.2).trans (Nat.add_le_add_left budget _)

end
end Gacs.Paper.Frontier.Cradle.Splice

