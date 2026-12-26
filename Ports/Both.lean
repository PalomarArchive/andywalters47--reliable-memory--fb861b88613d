module

public import Ports.Sides

/-! CLAUDE_1, 24 December 2026. §§18, 19.5, 20.7. **Four good samples in order.** Of sixteen samples the strike and its
repair spoil at most one, and each side loses at most five of the others. So at least five are left, and four of them in
order serve the final step: all cells around the task are tested, and on both sides either the colony shown there lets
all its cells send throughout, or nobody is shown. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical Control
noncomputable section
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon
open Stage Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter
variable {g : Goal} {j : MachineStage g} {e : j.Task} {k : Bool} {o : ℤ} {c d s T v₀ : Time} {lo hi : ℕ → Time}

/-- Around every colony which can be seen on a side nothing is damaged away from the strike. This is what the padding of
the task's window by three bodies gives. -/
def Calm (e : j.Task) (v₀ : Time) : Prop :=
  ∀ k o d T, Ten.nearSide j.s.next.B e.x k o → e.u ≤ d → T ≤ e.v → (T+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high ≤ d) →
    j.clearBand o d T

/-- **Four samples in order which are good for both sides.** -/
theorem good_samples (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true) (near : Gated.Near e)
    (hit : smudge j.s j.L j.h e.x e.a v₀) (calm : Calm e v₀) (cal : Calendar e lo hi) (first : e.u+1002*arc j.s ≤ lo 0)
    (start : s+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high ≤ e.u) (stop : v₀+20*j.s.high+1002*arc j.s ≤ s+c)
    (apart : ∀ r, r+1 < 16 → hi r+c < lo (r+1)) :
    ∃ p q r l, p < q ∧ q < r ∧ r < l ∧ l < 16 ∧ ∀ m ∈ [p,q,r,l], (∀ k, Good e k lo hi m) ∧
      (hi m < s ∨ s+c < lo m) ∧ ∀ x, around e x → ∀ t ∈ Set.Icc (lo m) (hi m), guard j.M j.h x t true := by
  have life (r) (on : r < 16) : e.u ≤ lo r ∧ hi r ≤ e.v := by
    have len := cal.span r on
    exact ⟨(cal.soon r on _ ⟨le_rfl,len⟩).1.le,(soon_open init (cal.soon r on _ ⟨len,le_rfl⟩)).2.le⟩
  have zero (r) (on : r < 16) : lo 0 ≤ lo r := by
    rcases Nat.eq_zero_or_pos r with h|h
    · rw [h]
    exact (cal.span 0 (by omega)).trans (le_self_add.trans (cal.apart 0 r h on))
  let P (k : Bool) := (Finset.range 16).filter fun r => hi r < s ∧ ¬Good e k lo hi r
  let Q (k : Bool) := (Finset.range 16).filter fun r => s+c < lo r ∧ ¬Good e k lo hi r
  have loss (k : Bool) : (P k).card+(Q k).card ≤ 5 := by
    refine side_loss (k:=k) (d:=e.u) (T:=min s e.v) (d':=max e.u (v₀+20*j.s.high)) (T':=e.v) ⟨?_,?_,?_⟩ ⟨?_,?_,?_⟩ ?_ init wide cal
    · intro o side
      exact calm k o _ _ side le_rfl (min_le_right _ _) (start.imp_left ((add_le_add_left (min_le_left _ _) _).trans))
    · intro r on
      obtain ⟨on,before,_⟩ := Finset.mem_filter.mp on
      have on := Finset.mem_range.mp on
      exact ⟨on,first.trans (zero r on),le_min before.le (life r on).2⟩
    · exact fun r on => (Finset.mem_filter.mp on).2.2
    · intro o side
      exact calm k o _ _ side (le_max_left _ _) le_rfl (.inr (le_max_right _ _))
    · intro r on
      obtain ⟨on,later,_⟩ := Finset.mem_filter.mp on
      have on := Finset.mem_range.mp on
      refine ⟨on,?_,(life r on).2⟩
      rcases le_total e.u (v₀+20*j.s.high) with h|h
      · rw [max_eq_right h]; exact stop.trans later.le
      rw [max_eq_left h]; exact first.trans (zero r on)
    · exact fun r on => (Finset.mem_filter.mp on).2.2
    intro r on m om
    obtain ⟨on,before,_⟩ := Finset.mem_filter.mp on
    obtain ⟨om,later,_⟩ := Finset.mem_filter.mp om
    by_contra! le
    have rm : lo m ≤ hi r := by
      rcases le.eq_or_lt with eq|lt
      · rw [eq]; exact cal.span r (Finset.mem_range.mp on)
      have one := cal.span m (Finset.mem_range.mp om)
      have two := le_self_add.trans (cal.apart m r lt (Finset.mem_range.mp on))
      exact one.trans (two.trans (cal.span r (Finset.mem_range.mp on)))
    exact ((later.trans_le rm).trans before).not_ge le_self_add
  let other := (P false ∪ Q false) ∪ (P true ∪ Q true)
  have few : other.card ≤ 11 := by
    have h1 := Finset.card_union_le (P false ∪ Q false) (P true ∪ Q true)
    have h2 := Finset.card_union_le (P false) (Q false)
    have h3 := Finset.card_union_le (P true) (Q true)
    have h4 := loss false
    have h5 := loss true
    change ((P false ∪ Q false) ∪ (P true ∪ Q true)).card ≤ 11
    omega
  obtain ⟨p,q,r,l,pq,qr,rl,on,all⟩ := clean_samples near hit start ((le_self_add).trans stop) cal.span apart life
    other few
  refine ⟨p,q,r,l,pq,qr,rl,on,fun m hm => ?_⟩
  obtain ⟨free,away,tests⟩ := all m hm
  have small : m < 16 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl <;> omega
  refine ⟨fun k => ?_,away,tests⟩
  by_contra bad
  apply free
  have mem : m ∈ P k ∪ Q k := by
    rcases away with h|h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr small,h,bad⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr small,h,bad⟩)
  cases k
  · exact Finset.mem_union_left _ mem
  exact Finset.mem_union_right _ mem

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.good_samples
