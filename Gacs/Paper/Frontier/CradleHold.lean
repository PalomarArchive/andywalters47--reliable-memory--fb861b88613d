module

public import Gacs.Paper.Frontier.CradleStill

/-! After the first physical observation, a quiet occupied cell keeps the message at every time through the last silent switch. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}
open SelfOrg Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ} {r : Stage p δ} {k : ℕ}

theorem hold : HoldGoal := by
  intro p δ r x t q big calm qt on
  have reg : Regular r.M.L.vacancy r.M.B r.h := r.ground.regular
  have first := Thirteen.latest reg.right reg.finite x q
  obtain ⟨a,aq,start,same,_⟩ := first
  let good (w : Time) := r.present x w ∧ r.hue (r.h x w) = r.hue (r.h x q)
  have ok : good a := by
    change r.M.L.present (r.h x q) at on
    unfold good Stage.present
    rw [←same]
    exact ⟨on,rfl⟩
  change good t
  by_contra fail
  let bad := {w | a ≤ w ∧ w ≤ t ∧ switch r.h x w ∧ ¬good w}
  have fin : bad.Finite := (reg.finite x t).subset fun _ g => ⟨g.2.1,g.2.2.1⟩
  obtain ⟨z,zt,tick,eq,last⟩ := Thirteen.latest reg.right reg.finite x t
  have ex : fin.toFinset.Nonempty := by
    refine ⟨z,fin.mem_toFinset.mpr ⟨last _ (aq.trans qt) start,zt,tick,fun v => fail ?_⟩⟩
    unfold good Stage.present at v ⊢
    rw [eq]; exact v
  let w := fin.toFinset.min' ex
  have mark : w ∈ bad := fin.mem_toFinset.mp (Finset.min'_mem _ _)
  obtain ⟨lo,hi,s,deny⟩ := mark
  have low : a < w := lt_of_le_of_ne lo (fun e => deny (e ▸ ok))
  obtain ⟨u,earlier,next,latest⟩ := Thirteen.prior reg.finite (zero_le.trans_lt low) s
  have prior : good u := by
    by_contra h
    exact next.1.not_ge (Finset.min'_le _ _ (fin.mem_toFinset.mpr
      ⟨latest a low start,next.1.le.trans hi,earlier,h⟩))
  obtain ⟨v,_,lag,_,seen,act⟩ := Fourteen.observation r.ok.2 reg.right reg.finite
    earlier next prior.1 (calm.1 _ hi)
  change r.h x v = r.h x u at seen
  have read : r.present x v := by
    unfold Stage.present
    rw [seen]
    exact prior.1
  obtain ⟨alive,hue⟩ := stillCall big calm (le_self_add.trans (lag.trans hi)) read
    (r.physical _ _ _ act)
  exact deny ⟨alive,hue.trans ((congrArg r.hue seen).trans prior.2)⟩

end
end Gacs.Paper.Frontier.Cradle.Splice

