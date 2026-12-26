module

public import Gacs.Paper.Frontier.HueEdge

/-! §§14.6, 21.12. An occupied cell can leave its place only on a call which finds
it dormant. So a cell keeps its place over any time in which no dormant call
clears it. Nothing here reads the test for a germ order. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open SelfOrg Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ}

/-- A call on a live cell leaves the place occupied. -/
theorem live_stays (r : Stage p δ) {z : ℤ} {v u : Time}
    (step : Follows (r.inputAt z v) (r.data z u))
    (old : r.present z v) (awake : (r.data z v).kind ≠ .latent) : r.present z u :=
  (p.present _ _).mpr (step.remains ⟨(p.present _ _).mp old,awake⟩)

/-- The first loss of a place is made by a call which finds the cell dormant. -/
theorem first_leave (r : Stage p δ) {z : ℤ} {a t : Time} (at' : a ≤ t)
    (guard : ∀ v ≤ t, Fourteen.guard r.M r.h z v true)
    (on : r.present z a) (off : ¬r.present z t) :
    ∃ u, a < u ∧ u ≤ t ∧ (∀ v, a ≤ v → v < u → r.present z v) ∧ ¬r.present z u ∧
      ∃ v < u, u < v+r.M.P.upper ∧ r.present z v ∧ (r.data z v).kind = .latent ∧
        Follows (r.inputAt z v) (r.data z u) := by
  have reg : Regular r.M.L.vacancy r.M.B r.h := r.ground.regular
  obtain ⟨y,hy,u,au,ut,gone,least⟩ := first_bad reg.right (Set.finite_singleton z)
    (fun _ s => ¬r.M.L.present s) rfl at' (by rintro _ rfl k; exact k on) off
  obtain rfl : y = z := hy
  have before : ∀ v, a ≤ v → v < u → r.present y v :=
    fun v av vu => not_not.mp (least _ rfl v av vu)
  refine ⟨u,au,ut,before,gone,?_⟩
  obtain ⟨b,bu,tick,_,last⟩ := Thirteen.latest reg.right reg.finite y u
  have now : b = u := by
    refine le_antisymm bu (not_lt.mp fun lt => ?_)
    have diff : r.h y u ≠ r.h y (max a b) := fun e => gone (by
      rw [e]
      exact before _ (le_max_left _ _) (max_lt au lt))
    obtain ⟨w,low,high,sw⟩ := Thirteen.change_between reg.right (max_lt au lt).le diff
    exact (last w high sw).not_gt ((le_max_right _ _).trans_lt low)
  subst now
  obtain ⟨q,sq,next,_⟩ := Thirteen.prior reg.finite (zero_le.trans_lt au) tick
  have held : r.present y q := by
    have flat : r.h y (max a q) = r.h y q := by
      by_contra diff
      obtain ⟨w,low,high,sw⟩ := Thirteen.change_between reg.right (le_max_right a q) diff
      exact (next.2.2 w low sw).not_gt (high.trans_lt (max_lt au next.1))
    change r.M.L.present (r.h y q)
    rw [←flat]
    exact before _ (le_max_left _ _) (max_lt au next.1)
  obtain ⟨v,_,lag,near,seen,act⟩ := Fourteen.observation r.ok.2 reg.right reg.finite
    sq next held (guard b ut)
  have pos := r.M.P.pos
  have vb : v < b := (lt_add_of_pos_right _ (by positivity : 0 < r.M.P.lower/4)).trans_le lag
  have read : r.present y v := by
    change r.M.L.present (r.h y v)
    rw [show r.h y v = r.h y q from seen]
    exact held
  have step := r.physical _ _ _ act
  exact ⟨v,vb,near,read,not_not.mp fun awake => gone (live_stays r step read awake),step⟩

/-- So a place is kept as long as every call which finds the cell dormant keeps it. -/
theorem keeps_place (r : Stage p δ) {z : ℤ} {a t : Time} (at' : a ≤ t)
    (guard : ∀ v ≤ t, Fourteen.guard r.M r.h z v true) (on : r.present z a)
    (wakes : ∀ v u, v < u → u ≤ t → a < u → r.present z v → (r.data z v).kind = .latent →
      Follows (r.inputAt z v) (r.data z u) → r.present z u) :
    r.present z t := by
  by_contra off
  obtain ⟨u,au,ut,_,gone,v,vu,_,there,lat,step⟩ := first_leave r at' guard on off
  exact gone (wakes v u vu ut au there lat step)

#print axioms first_leave
#print axioms keeps_place
end
end Gacs.Paper.Frontier.Cradle.Splice
