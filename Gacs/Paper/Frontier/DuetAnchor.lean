module

public import Gacs.Paper.Frontier.DuetExisting

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

/-- Reuse the actual strike at any anchor where it is still active.
No new damage set or prospective guard is postulated. -/
theorem atAnchor (_wet : e.Struck) {y : ℤ}
    (b : Twenty.hitAt j.s j.L j.h e.x e.a false y t)
    (again : Ten.active j.s.next.high a t) : Twenty.guarded j.r j.h e.x a true := by
  -- The direct guard itself supplies deletion at the original hit.
  -- A different anchor need only put both dates within one link.
  intro u time damaged
  obtain ⟨z,loc,mark⟩ := damaged
  have bad : Nineteen.marked j.s j.L j.h z u := (marked_iff j.r j.h z u).mp mark
  have cut : ¬ Nineteen.marked j.s j.L j.h y t :=
    fun m => e.openAt t b.2.1 ⟨y,b.1,(marked_iff j.r j.h y t).mpr m⟩
  have d : |y-z| < Ten.grip (j.s.next.B:ℤ) := by
    unfold Ten.grip
    have i := Ten.in_I.mp b.1
    have h := Ten.in_I.mp loc
    simp only [Bool.false_eq_true,ite_false,ite_true] at i h
    generalize hb : (atLevel (Assembly.receiver.design g).base j.n).next.B = B at h
    have hB : j.s.next.B = B := hb
    rw [← hB] at h
    rw [abs_lt]
    omega
  have l : Ten.link (Eleven.size j.s.plan.large (j.s.n+1)) (Ten.point y t) (Ten.point z u) := by
    change Restore.near (Ten.grip (j.s.next.B:ℤ)) y z ∧
      Ten.within (5*(upper j.s.plan.R (j.s.n+1):ℝ)) (-(t:ℝ)) (-(u:ℝ))
    refine ⟨by rw [abs_lt] at d; unfold Restore.near; omega,?_⟩
    obtain ⟨v₀,v₁⟩ := again
    obtain ⟨w₀,w₁⟩ := time
    rw [← NNReal.coe_lt_coe] at v₀ w₀
    rw [← NNReal.coe_le_coe] at v₁ w₁
    simp only [Level.high,Level.next] at v₀ w₀ v₁ w₁
    push_cast at v₀ w₀ v₁ w₁
    constructor <;> linarith! only [v₀,v₁,w₀,w₁]
  exact Ten.linkedDeletion _ _ _ _ _ ((Ten.damage_iff ..).mpr b.2.2) cut l bad


end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

