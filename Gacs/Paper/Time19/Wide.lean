module

public import Gacs.Paper.Time19.ClockGoal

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

theorem wideIsland : WideIsland := by
  intro D δ j e wet
  obtain ⟨t,y,b⟩ := wet.1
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
    generalize hb : (atLevel D.base j.n).next.B = B at h
    have hB : j.s.next.B = B := hb
    rw [← hB] at h
    rw [abs_lt]
    omega
  have l : Ten.link (Eleven.size j.s.plan.large (j.s.n+1)) (Ten.point y t) (Ten.point z u) := by
    change Restore.near (Ten.grip (j.s.next.B:ℤ)) y z ∧
      Ten.within (5*(upper j.s.plan.R (j.s.n+1):ℝ)) (-(t:ℝ)) (-(u:ℝ))
    refine ⟨by rw [abs_lt] at d; unfold Restore.near; omega,?_⟩
    obtain ⟨v₀,v₁⟩ := b.2.1
    obtain ⟨w₀,w₁⟩ := time
    rw [← NNReal.coe_lt_coe] at v₀ w₀
    rw [← NNReal.coe_le_coe] at v₁ w₁
    simp only [Level.high,Level.next] at v₀ w₀ v₁ w₁
    push_cast at v₀ w₀ v₁ w₁
    constructor <;> linarith! only [v₀,v₁,w₀,w₁]
  exact Ten.linkedDeletion _ _ _ _ _ ((Ten.damage_iff ..).mpr b.2.2) cut l bad

theorem shorter (e : j.Task) (clock : Twenty.Clock j.r j.h j.c j.M)
    (wide : Twenty.guarded j.r j.h e.x e.a true)
    (room : 400000000 ≤ j.s.plan.R) :
    e.v ≤ e.u+3*j.s.high+j.s.next.high := by
  let d := e.u+3*j.s.high
  let y := d+j.s.next.high
  by_contra! over
  have date : y < e.v := over
  have paid : 3*j.s.high ≤ j.s.next.high :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 56000001) zero_le)
      (le_add_self.trans (anchor_room _ room))
  have limit : y+3*j.s.high ≤ e.a+3*j.s.next.high := by
    rw [show e.a+3*j.s.next.high = e.a+2*j.s.next.high+j.s.next.high by ring]
    exact add_le_add (date.le.trans e.event.2.2.2) paid
  have first : e.u ≤ d := le_self_add
  have order : d ≤ y := le_self_add
  have same (t : Time) (start : d ≤ t) (stop : t ≤ y) :
      decoded j.r j.h e.x t = decoded j.r j.h e.x e.u :=
    Fourteen.throughout (right_discrete (decoded_grid j.r j.h j.gridline))
      e.event.2.2.1 (first.trans start) (stop.trans_lt date)
  have active : j.U.L.present (decoded j.r j.h e.x d) := by
    erw [same d le_rfl order]
    exact e.event.2.1
  have early := (Twenty.first j.r j.h e.event).1
  have monitor : Twenty.wideWatch j.r j.h e.x e.x e.a d y :=
    ⟨wide,by simp,add_le_add_left early _,limit,active⟩
  have stop := clock.ongoing _ _ _ _ _ monitor order
    (fun t low top => (same t low top).trans (same d le_rfl order).symm)
  exact stop.not_ge le_self_add

end
end Gacs.Paper.Frontier.Time19
