module

public import Gacs.Paper.Uniform.CopyHop

/-! §§18.1–5 → 19.8. Local service suffices for a complete
copy in linear time in Q even when the width ratio grows.
We debit the handoff induction on the true slice count rather
than running the coarse λ S Q loop of p.178 on each small
packet. A fixed layout cannot pay P* such loops at S=P. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Fabric.Path
open Twelve
noncomputable section
variable {s : Level} (r : Path s.Q) {α : Type} (l : Log α)

/-- Count in advances of the lower clock. Mail clearing is
charged separately. The last certified slice has two upper
dwells of slack for Receive-mail. -/
def cost := 3 * (s.Q + 2*r.n)

theorem bill : r.cost ≤ 9*s.Q := by
  have := r.length
  unfold cost; omega

private theorem slack {d : ℕ} (h : d < r.n) :
    due s l (r.rank d (r.dst d)+1)+2*s.high ≤ l.start + r.cost*s.low := by
  have b := (r.bounds h).2
  have m : r.rank d (r.dst d)+2 ≤ s.Q+2*r.n := by unfold rank; omega
  have u : 2*s.high ≤ 3*s.low := (limits s).2.2.2.2
  have j := mul_le_mul' u (show ((r.rank d (r.dst d)+2:ℕ):Time) ≤ (s.Q+2*r.n:ℕ)
    by exact_mod_cast m)
  unfold due cost
  push_cast at j ⊢
  rw [show l.start+2*s.high*((r.rank d (r.dst d):Time)+1)+2*s.high =
      l.start+2*s.high*((r.rank d (r.dst d):Time)+2) by ring]
  apply add_le_add_right
  exact j.trans (le_of_eq (by ring))

theorem written (move : r.service l) (load : r.latch l)
    (h : l.start + r.cost*s.low ≤ l.finish) (d : ℕ) (p : d < r.n) :
    l.last (r.dst d) (r.slot d) = l.old (r.src d) (r.origin d) := by
  have t := (r.slack l p).trans h
  have k : r.hop d (r.dst d) := ⟨p,(r.bounds p).1,le_rfl⟩
  have b := r.arrival l move d _ k ((le_add_of_nonneg_right zero_le).trans t)
  rw [← r.receiving]
  exact load d p _ t b

/-- The full received word is the original word, with only
a change in the grouping into cells. k increases in oriented
address order, opposite to the posting order. -/
theorem copied (move : r.service l) (load : r.latch l)
    (h : l.start + r.cost*s.low ≤ l.finish) (k : ℕ) (p : k < r.n) :
    l.last (r.b + k/r.T) (k%r.T) = l.old (r.a + k/r.S) (k%r.S) := by
  have e : r.index (r.n-1-k) = k := by unfold index; omega
  simpa only [src,dst,slot,origin,e] using
    r.written l move load h (r.n-1-k) (by omega)

end
end Gacs.Paper.Uniform.Fabric.Path
