module

public import Ports.Line
public import Gacs.Paper.Frontier.ReceiptSideGoal

/-! CLAUDE_1, 23 December 2026. §§10.4, 18, 20.7. A strike and the samples of one group. All damage in the padded
window of a struck task lies within a few dwells of one date, so every cell of the receiver, of its arms and of both
neighbours is tested on all other dates. The samples of a group lie far apart, so the strike and the repair after it
disturb at most one of them, and four clean samples in order are left even if several others are lost for other
reasons, such as a neighbour which is too old to send. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Stage
variable {D : Design} {δ : ℝ} {j : Stage D δ} {x : ℤ} {t v₀ : Time}

/-- Cells whose own test region lies in the padded window of the task. -/
def around (e : j.Task) (x : ℤ) : Prop := Ten.I j.s.B x true ⊆ Ten.I j.s.next.B e.x true

/-- From nearly two bodies on the left to three on the right: the task's own colony, its arms and both neighbours. -/
theorem around_of {e : j.Task} (lo : e.x-2*(j.s.next.B:ℤ) ≤ x) (hi : x ≤ e.x+3*(j.s.next.B:ℤ)) : around e x := by
  have wide : 100*(j.s.B:ℤ) ≤ j.s.next.B := by
    have h : j.s.next.B = j.s.B*j.s.Q := (limits j.s).1.trans (Nat.mul_comm _ _)
    have q : 100 ≤ j.s.Q := by have := (stages j.s).1; omega
    rw [h]; push_cast
    have := mul_le_mul_of_nonneg_left (show (100:ℤ) ≤ j.s.Q by exact_mod_cast q) (Int.natCast_nonneg j.s.B)
    linarith
  intro y h
  rw [Ten.in_I] at h ⊢
  simp only [ite_true] at h ⊢
  omega

/-- **Every cell around a struck task is tested on every date some dwells away from the strike.** -/
theorem tested {e : j.Task} (near : Gated.Near e) (hit : smudge j.s j.L j.h e.x e.a v₀) (on : around e x)
    (date : t ∈ Set.Icc e.u e.v) (off : t+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high ≤ t) : guard j.M j.h x t true := by
  obtain ⟨y,hy⟩ := hit
  apply Fourteen.cover
  rintro w low high ⟨z,side,bad⟩
  change t < w+4*j.s.high at low
  change w ≤ t+3*j.s.high at high
  have early : e.a < w+2*j.s.next.high := by
    apply (completed e).window.early
    exact date.1.trans_lt (low.trans_le (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) w))
  have late : w ≤ e.a+3*j.s.next.high :=
    high.trans ((add_le_add_left date.2 _).trans (completed e).window.stop)
  have close := (near y v₀ hy z w ⟨on side,⟨early,late⟩,bad⟩).2
  unfold narrow at close
  have h := abs_lt.mp close
  have low' : (t:ℝ) < w+4*j.s.high := by exact_mod_cast low
  have high' : (w:ℝ) ≤ t+3*j.s.high := by exact_mod_cast high
  have pos : (0:ℝ) ≤ j.s.high := NNReal.coe_nonneg _
  rcases off with q|q
  · have q' : (t:ℝ)+20*j.s.high ≤ v₀ := by exact_mod_cast q
    linarith [h.1,h.2]
  have q' : (v₀:ℝ)+20*j.s.high ≤ t := by exact_mod_cast q
  linarith [h.1,h.2]

/-- Of any stretches that follow each other at distance more than `c`, one interval of length `c` meets at most one. -/
theorem one_lost {n : ℕ} {lo hi : ℕ → Time} {c s : Time} (span : ∀ r < n, lo r ≤ hi r)
    (apart : ∀ r, r+1 < n → hi r+c < lo (r+1)) :
    ∃ lost, ∀ r < n, r ≠ lost → hi r < s ∨ s+c < lo r := by
  have far : ∀ m r, r+1+m < n → hi r+c < lo (r+1+m) := by
    intro m
    induction m with
    | zero => exact fun r h => apart r h
    | succ m ih =>
      intro r h
      exact (ih r (by omega)).trans_le
        ((span _ (by omega)).trans (le_self_add.trans (apart (r+1+m) (by omega)).le))
  by_cases h : ∃ r < n, ¬(hi r < s ∨ s+c < lo r)
  · obtain ⟨l,on,bad⟩ := h
    have m₁ : s ≤ hi l := le_of_not_gt fun q => bad (.inl q)
    have m₂ : lo l ≤ s+c := le_of_not_gt fun q => bad (.inr q)
    refine ⟨l,fun r hr ne => ?_⟩
    rcases Nat.lt_or_gt_of_ne ne with q|q
    · left
      have f := far (l-(r+1)) r (by omega)
      rw [show r+1+(l-(r+1)) = l by omega] at f
      exact lt_of_add_lt_add_right (f.trans_le m₂)
    right
    have f := far (r-(l+1)) l (by omega)
    rw [show l+1+(r-(l+1)) = r by omega] at f
    exact (add_le_add_left m₁ c).trans_lt f
  exact ⟨n,fun r hr _ => by_contra fun q => h ⟨r,hr,q⟩⟩

/-- **Four samples in order are left** as long as at most twelve of the sixteen are lost. -/
theorem four_left (lost : Finset ℕ) (few : lost.card ≤ 12) :
    ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < 16 ∧ a ∉ lost ∧ b ∉ lost ∧ c ∉ lost ∧ d ∉ lost := by
  have card : 4 ≤ (Finset.range 16 \ lost).card := by
    have := Finset.le_card_sdiff lost (Finset.range 16)
    rw [Finset.card_range] at this
    omega
  obtain ⟨s,sub,four⟩ := Finset.exists_subset_card_eq card
  let f := s.orderEmbOfFin four
  have on (i) : f i ∈ Finset.range 16 \ lost := sub (s.orderEmbOfFin_mem four i)
  have low (i) := Finset.mem_range.mp (Finset.mem_sdiff.mp (on i)).1
  have free (i) := (Finset.mem_sdiff.mp (on i)).2
  exact ⟨f 0,f 1,f 2,f 3,f.strictMono (by decide),f.strictMono (by decide),f.strictMono (by decide),low 3,
    free 0,free 1,free 2,free 3⟩

/-- The strike, the sixteen samples, and up to eleven samples lost for other reasons. The dates before the strike are
kept clear of it by 20 dwells; `c` covers these, the scatter of the strike, and any repair time wanted. -/
theorem clean_samples {e : j.Task} (near : Gated.Near e) (hit : smudge j.s j.L j.h e.x e.a v₀)
    {lo hi : ℕ → Time} {c s : Time} (start : s+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high ≤ e.u) (stop : v₀+20*j.s.high ≤ s+c)
    (span : ∀ r < 16, lo r ≤ hi r) (apart : ∀ r, r+1 < 16 → hi r+c < lo (r+1))
    (life : ∀ r < 16, e.u ≤ lo r ∧ hi r ≤ e.v) (other : Finset ℕ) (few : other.card ≤ 11) :
    ∃ p q r l, p < q ∧ q < r ∧ r < l ∧ l < 16 ∧ ∀ m ∈ [p,q,r,l], m ∉ other ∧ (hi m < s ∨ s+c < lo m) ∧
      ∀ x, around e x → ∀ t ∈ Set.Icc (lo m) (hi m), guard j.M j.h x t true := by
  obtain ⟨z,hz⟩ := one_lost (s:=s) span apart
  obtain ⟨p,q,r,l,pq,qr,rl,on,fp,fq,fr,fl⟩ := four_left (insert z other)
    ((Finset.card_insert_le _ _).trans (by omega))
  refine ⟨p,q,r,l,pq,qr,rl,on,fun m hm => ?_⟩
  have h' : m < 16 ∧ m ∉ insert z other := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl
    · exact ⟨by omega,fp⟩
    · exact ⟨by omega,fq⟩
    · exact ⟨by omega,fr⟩
    exact ⟨on,fl⟩
  have ne : m ≠ z := fun q => h'.2 (q ▸ Finset.mem_insert_self _ _)
  have away := hz m h'.1 ne
  refine ⟨fun q => h'.2 (Finset.mem_insert_of_mem q),away,fun x hx t d => ?_⟩
  refine tested near hit hx ⟨(life m h'.1).1.trans d.1,d.2.trans (life m h'.1).2⟩ ?_
  rcases away with q|q
  · exact start.imp (fun h => (add_le_add_left (d.2.trans q.le) _).trans h) fun h => h.trans ((life m h'.1).1.trans d.1)
  exact .inr (stop.trans (q.le.trans d.1))

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.clean_samples
