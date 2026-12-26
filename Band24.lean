module

public import Ports.Filled

/-! commonLatch on the joint tree (Flank24), 24 Dec. **Each visible neighbour is hit by at most one island.**

For a clear task the filters (`Thin`, `cleanSide`) speak only of the core, 1.6 bodies left to 2.6
right of the task. The neighbours' bands reach 3.1 left and 4.1 right. So the fact used on struck
tasks (`Thrust.calm_of`: nothing is damaged around the task away from the strike) has no
counterpart with one date. What the wide guard alone gives is per colony: the band of one
neighbour is 3.2 bodies wide, under the 4.4 of `Twenty.grouped_grip`, so all its hits lie within
fifteen dwells of one date. No strike, no `Near`, no `Thin` is used. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Clear24
set_option linter.concreteInstances false
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Stage
open WorkBand.Cycle WorkBand.Cycle.Shelter
set_option maxRecDepth 4300
set_option maxHeartbeats 2500000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task} {k : Bool} {o : ℤ}

theorem band_calm (wide : Twenty.guarded j.r j.h e.x e.a true)
    (side : Ten.nearSide j.s.next.B e.x k o) :
    ∃ v, ∀ d T, e.u ≤ d → T ≤ e.v → (T+20*j.s.high ≤ v ∨ v+20*j.s.high ≤ d) →
      j.clearBand o d T := by
  have pos : (0:ℝ) ≤ j.s.high := NNReal.coe_nonneg _
  have inI (z : ℤ) (reach : j.reach o z) : z ∈ Ten.I j.s.next.B e.x true := by
    unfold Stage.reach at reach
    rw [Ten.in_I]
    cases k <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at side ⊢ <;> omega
  have act (t : Time) (lo : e.u < t+6*j.s.high) (hi : t ≤ e.v+3*j.s.high) :
      Ten.active j.s.next.high e.a t :=
    ⟨(completed e).window.early t lo,hi.trans (completed e).window.stop⟩
  by_cases any : ∃ z t, j.reach o z ∧ e.u < t+6*j.s.high ∧ t ≤ e.v+3*j.s.high ∧ j.h z t ∈ j.L.L.bad
  · obtain ⟨z₀,t₀,r₀,lo₀,hi₀,bad₀⟩ := any
    refine ⟨t₀,fun d T start stop off z reach t lo hi bad => ?_⟩
    have lo' : e.u < t+6*j.s.high := by
      have a := start.trans_lt lo
      rify at a ⊢; linarith only [a,pos]
    have hi' : t ≤ e.v+3*j.s.high := by
      rify at hi stop ⊢; linarith only [hi,stop]
    have close : 10*|z₀-z| < 44*(j.s.next.B:ℤ) := by
      unfold Stage.reach at r₀ reach
      have nb : (0:ℤ) ≤ j.s.next.B := Int.natCast_nonneg _
      rcases abs_cases (z₀-z) with ⟨eq,_⟩|⟨eq,_⟩ <;> rw [eq] <;> omega
    have grip := (Twenty.grouped_grip (r:=j.r) (h:=j.h) wide ⟨inI z₀ r₀,act t₀ lo₀ hi₀,bad₀⟩
      ⟨inI z reach,act t lo' hi',bad⟩ close).2
    have n := abs_lt.mp grip
    rcases off with q|q
    · rify at q hi; linarith only [n.1,n.2,q,hi,pos]
    rify at q lo; linarith only [n.1,n.2,q,lo,pos]
  refine ⟨0,fun d T start stop _ z reach t lo hi bad => any ⟨z,t,reach,?_,?_,bad⟩⟩
  · have a := start.trans_lt lo
    rify at a ⊢; linarith only [a,pos]
  rify at hi stop ⊢; linarith only [hi,stop]

/-- A clear task is never at risk: `risk` asks for a hit on the home body. -/
theorem no_risk (clear : e.clearWork) (a b : Time) : ¬risk (completed e).window a b :=
  fun ⟨w,hit,_⟩ => clear w hit

/-- **At most two islands around a task**, whatever its kind. Away from two dates nothing is
damaged in the whole padded window (3.1 bodies left to 4.1 right). The struck case has one date
(`Shelter.undamaged`, from `Near`); a clear task has no such filter outside its core. -/
theorem two_dates (wide : Twenty.guarded j.r j.h e.x e.a true) :
    ∃ v₀ v₁ : Time, ∀ x ∈ Ten.I j.s.next.B e.x true, ∀ t, e.u < t+6*j.s.high → t ≤ e.v+3*j.s.high →
      (t+15*j.s.high ≤ v₀ ∨ v₀+15*j.s.high ≤ t) → (t+15*j.s.high ≤ v₁ ∨ v₁+15*j.s.high ≤ t) →
      j.h x t ∉ j.L.L.bad := by
  have pos : (0:ℝ) ≤ j.s.high := NNReal.coe_nonneg _
  have nb : (0:ℤ) ≤ j.s.next.B := Int.natCast_nonneg _
  have act (t : Time) (lo : e.u < t+6*j.s.high) (hi : t ≤ e.v+3*j.s.high) :
      Ten.active j.s.next.high e.a t :=
    ⟨(completed e).window.early t lo,hi.trans (completed e).window.stop⟩
  have far {z t y u} (hz : z ∈ Ten.I j.s.next.B e.x true) (lz : e.u < t+6*j.s.high)
      (uz : t ≤ e.v+3*j.s.high) (bz : j.h z t ∈ j.L.L.bad) (hy : y ∈ Ten.I j.s.next.B e.x true)
      (ly : e.u < u+6*j.s.high) (uy : u ≤ e.v+3*j.s.high) (by' : j.h y u ∈ j.L.L.bad)
      (off : u+15*j.s.high ≤ t ∨ t+15*j.s.high ≤ u) : 44*(j.s.next.B:ℤ) ≤ 10*|z-y| := by
    by_contra close
    have n := abs_lt.mp (Twenty.grouped_grip (r:=j.r) (h:=j.h) wide ⟨hz,act t lz uz,bz⟩
      ⟨hy,act u ly uy,by'⟩ (not_le.mp close)).2
    rcases off with q|q
    · rify at q; linarith only [n.1,n.2,q,pos]
    rify at q; linarith only [n.1,n.2,q,pos]
  by_cases one : ∃ z t, z ∈ Ten.I j.s.next.B e.x true ∧ e.u < t+6*j.s.high ∧ t ≤ e.v+3*j.s.high ∧
      j.h z t ∈ j.L.L.bad
  · obtain ⟨z₀,t₀,h₀,l₀,u₀,b₀⟩ := one
    by_cases two : ∃ z t, z ∈ Ten.I j.s.next.B e.x true ∧ e.u < t+6*j.s.high ∧ t ≤ e.v+3*j.s.high ∧
        j.h z t ∈ j.L.L.bad ∧ (t+15*j.s.high ≤ t₀ ∨ t₀+15*j.s.high ≤ t)
    · obtain ⟨z₁,t₁,h₁,l₁,u₁,b₁,o₁⟩ := two
      refine ⟨t₀,t₁,fun x hx t lo hi off₀ off₁ bad => ?_⟩
      have d₀ := far h₀ l₀ u₀ b₀ hx lo hi bad off₀
      have d₁ := far h₁ l₁ u₁ b₁ hx lo hi bad off₁
      have d₂ := far h₀ l₀ u₀ b₀ h₁ l₁ u₁ b₁ o₁
      rw [Ten.in_I] at h₀ h₁ hx
      simp only [ite_true] at h₀ h₁ hx
      rcases abs_cases (z₀-x) with ⟨e₀,_⟩|⟨e₀,_⟩ <;> rcases abs_cases (z₁-x) with ⟨e₁,_⟩|⟨e₁,_⟩ <;>
        rcases abs_cases (z₀-z₁) with ⟨e₂,_⟩|⟨e₂,_⟩ <;> rw [e₀] at d₀ <;> rw [e₁] at d₁ <;>
        rw [e₂] at d₂ <;> omega
    exact ⟨t₀,t₀,fun x hx t lo hi off _ bad => two ⟨x,t,hx,lo,hi,bad,off⟩⟩
  exact ⟨0,0,fun x hx t lo hi _ _ bad => one ⟨x,t,hx,lo,hi,bad⟩⟩

#print axioms no_risk
#print axioms two_dates
#print axioms band_calm
end
end Gacs.Paper.Frontier.Cradle.Glass.Clear24
