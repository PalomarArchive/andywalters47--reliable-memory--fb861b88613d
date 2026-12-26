module

public import Calm24

/-! commonLatch on the joint tree, 24 Dec. **A clear task has one island date per side.**

The home body of a clear task is never hit. What is left of the padded window on either side is
three bodies wide, under the 4.4 of `Twenty.grouped_grip`. So all hits left of the task lie near
one date `vL`, all hits right of it near one date `vR`. A neighbour that does not overlap the
home colony has its whole band on its own side or on the home body, so only its own side's date
matters to it (`Sided.band`). This is what keeps the count of the struck case (one strike, two
stretches per side) valid for clear tasks, where two islands may stand in the window. -/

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
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task} {k : Bool}
  {o x : ℤ} {d t T vL vR : Time}

/-- Away from `v`, nothing is damaged on side `k` of the padded window. -/
def SideClean (e : j.Task) (k : Bool) (v : Time) : Prop :=
  ∀ x ∈ Ten.I j.s.next.B e.x true, (if k then e.x ≤ x else x < e.x) → ∀ t, e.u < t+6*j.s.high →
    t ≤ e.v+3*j.s.high → (t+15*j.s.high ≤ v ∨ v+15*j.s.high ≤ t) → j.h x t ∉ j.L.L.bad

theorem side_clean (wide : Twenty.guarded j.r j.h e.x e.a true) (clear : e.clearWork) (k : Bool) :
    ∃ v, SideClean e k v := by
  have pos : (0:ℝ) ≤ j.s.high := NNReal.coe_nonneg _
  have nb : (0:ℤ) ≤ j.s.next.B := Int.natCast_nonneg _
  have act (t : Time) (lo : e.u < t+6*j.s.high) (hi : t ≤ e.v+3*j.s.high) :
      Ten.active j.s.next.high e.a t :=
    ⟨(completed e).window.early t lo,hi.trans (completed e).window.stop⟩
  -- a hit on side `k` is off the home body
  have out {z t} (hz : z ∈ Ten.I j.s.next.B e.x true) (lz : e.u < t+6*j.s.high)
      (uz : t ≤ e.v+3*j.s.high) (bz : j.h z t ∈ j.L.L.bad) : ¬z ∈ Ten.I j.s.next.B e.x false :=
    fun home => clear t ⟨z,home,act t lz uz,bz⟩
  by_cases any : ∃ z t, z ∈ Ten.I j.s.next.B e.x true ∧ (if k then e.x ≤ z else z < e.x) ∧
      e.u < t+6*j.s.high ∧ t ≤ e.v+3*j.s.high ∧ j.h z t ∈ j.L.L.bad
  · obtain ⟨z₀,t₀,h₀,s₀,l₀,u₀,b₀⟩ := any
    refine ⟨t₀,fun z hz sz t lo hi off bad => ?_⟩
    have o₀ := out h₀ l₀ u₀ b₀
    have o₁ := out hz lo hi bad
    have close : 10*|z₀-z| < 44*(j.s.next.B:ℤ) := by
      rw [Ten.in_I] at h₀ hz o₀ o₁
      simp only [ite_true,Bool.false_eq_true,ite_false] at h₀ hz o₀ o₁
      cases k <;> simp only [ite_true,Bool.false_eq_true,ite_false] at s₀ sz <;>
        rcases abs_cases (z₀-z) with ⟨eq,_⟩|⟨eq,_⟩ <;> rw [eq] <;> omega
    have n := abs_lt.mp (Twenty.grouped_grip (r:=j.r) (h:=j.h) wide ⟨h₀,act t₀ l₀ u₀,b₀⟩
      ⟨hz,act t lo hi,bad⟩ close).2
    rcases off with q|q
    · rify at q; linarith only [n.1,n.2,q,pos]
    rify at q; linarith only [n.1,n.2,q,pos]
  exact ⟨0,fun z hz sz t lo hi _ bad => any ⟨z,t,hz,sz,lo,hi,bad⟩⟩

/-- **The band of a neighbour that does not overlap the home colony is undamaged away from its
own side's date.** The part of its band over the home body is clean because the task is clear. -/
theorem SideClean.band (c : SideClean e k vL) (clear : e.clearWork)
    (side : Ten.nearSide j.s.next.B e.x k o) (far : (j.s.next.B:ℤ) ≤ |o-e.x|) (start : e.u ≤ d)
    (stop : T ≤ e.v) (off : T+20*j.s.high ≤ vL ∨ vL+20*j.s.high ≤ d) : j.clearBand o d T := by
  have pos : (0:ℝ) ≤ j.s.high := NNReal.coe_nonneg _
  have nb : (0:ℤ) ≤ j.s.next.B := Int.natCast_nonneg _
  intro z reach t lo hi bad
  have lo' : e.u < t+6*j.s.high := by
    have h := start.trans_lt lo
    rify at h ⊢; linarith only [h,pos]
  have hi' : t ≤ e.v+3*j.s.high := by rify at hi stop ⊢; linarith only [hi,stop]
  have act : Ten.active j.s.next.high e.a t :=
    ⟨(completed e).window.early t lo',hi'.trans (completed e).window.stop⟩
  have wideZ : z ∈ Ten.I j.s.next.B e.x true := by
    unfold Stage.reach at reach
    rw [Ten.in_I]
    cases k <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at side ⊢ <;> omega
  have notHome : ¬z ∈ Ten.I j.s.next.B e.x false := fun home => clear t ⟨z,home,act,bad⟩
  have mine : (if k then e.x ≤ z else z < e.x) := by
    unfold Stage.reach at reach
    rw [Ten.in_I] at notHome
    simp only [Bool.false_eq_true,ite_false] at notHome
    cases k <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at side ⊢ <;>
      rcases abs_cases (o-e.x) with ⟨eq,_⟩|⟨eq,_⟩ <;> rw [eq] at far <;> omega
  refine c z wideZ mine t lo' hi' ?_ bad
  rcases off with q|q
  · left; rify at q hi ⊢; linarith only [q,hi,pos]
  right; rify at q lo ⊢; linarith only [q,lo,pos]

#print axioms side_clean
#print axioms SideClean.band
end
end Gacs.Paper.Frontier.Cradle.Glass.Clear24
