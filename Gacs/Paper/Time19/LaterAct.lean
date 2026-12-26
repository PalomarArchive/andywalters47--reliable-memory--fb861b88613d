module

public import Gacs.Paper.Time19.LaterGrid

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ}
  {lo hi t v w q r z a u : Time} {pivot : ℕ}
variable {g : Goal} {j : Stage (installed g) g.val} {i : ℕ} {k y : Time}
    (b : Stretch j o lo hi pivot) (h : Later j o lo hi i k t y)

include b h

theorem Later.act (dq : q ∈ Set.Icc lo hi) (dv : v ∈ Set.Icc lo hi)
    (call : PhysicalRead j.A (WorkBand.point j o 0) q v)
    (stamp : switch j.h (WorkBand.point j o 0) v)
    (hot : start j.s ≤ heightAt j o 0 q) (short : heightAt j o 0 q < endAge j.s)
    (old : accurate j (j.L.L.rand (j.h o t)) y q (j.h (WorkBand.point j o 0) q)) :
    accurate j (j.L.L.rand (j.h o t)) y v (j.h (WorkBand.point j o 0) v) := by
  let x := WorkBand.point j o 0
  have next : saved (Ribbon.receiver305 g) j (j.h x v) =
      nextPair j.s (heightAt j o 0 q) (saved (Ribbon.receiver305 g) j (j.h x q))
        (j.L.L.rand (j.h x q)) (j.data x q).marchWait.val := sampled (Ribbon.receiver305 g) j b dq dv call.called hot short
  unfold x at next
  rw [zeroPoint] at call stamp old next ⊢
  rw [atRoot] at next
  constructor
  · intro pre _
    rw [next]
    exact h.beforeRead b pre stamp dq.1 call old
  intro post
  rw [next]
  rcases post.eq_or_lt with rfl|after
  · exact h.inRead call old
  exact h.afterRead b after dv.2 call old

end
end Gacs.Paper.Frontier.Time19
