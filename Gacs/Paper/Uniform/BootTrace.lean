module

public import Gacs.Paper.Uniform.BootFeed

/-! I → 19.5. Serial formatting on local work reads. One
earlier occupied step publishes the program size. The final
first-quarter read starts the countdown, then each second-
quarter read consumes one binary place up to saturation.
The observations expose the actual previous writes, same
position, clock marks and room, not the formatted value. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Boot
open Nine Twelve Frontier
open scoped Classical
noncomputable section

variable (α : Type) [Fintype α]
def fullWidth (x : Sample) := reserve x + Table.size α + (width x + width x) ≤ x.slots.utility

theorem wide (x : Sample) (h : fullWidth α x) : fits x ∧ roomy α x := by
  change reserve x + _ + _ ≤ _ at h
  change reserve x ≤ _ ∧ _ ≤ x.slots.utility - reserve x
  omega

variable {α} (a : Table.Program α) (r : Higher)
def actual := Table.writer a (spare α r)
variable (x : Sample)

structure Sequence where
  sample : ℕ → Sample
  endAt : ℕ
  reached : sample endAt = x
  prep : early (sample 1)
  later : ∀ t, 2 ≤ t → t < endAt → ¬early (sample t)
  paid : atDigit x + 2 ≤ endAt
  clean : ∀ t, t < endAt → Table.clean (sample t)
  active : ∀ t, t < endAt → live (sample t)
  room : ∀ t, t < endAt → fullWidth α (sample t)
  level : ∀ t, t < endAt → (sample t).s = x.s
  address : ∀ t, t < endAt → ordinal (sample t) = ordinal x
  previous : ∀ t, t < endAt → ∃ g, sample (t+1) = observe (actual a r) (sample t) g

namespace Sequence
variable {a r x} (w : Sequence a r x)
include w

theorem survived (t : ℕ) (e : t < w.endAt) : (next (w.sample t)).kind ≠ .vac := by
  have h := Control.with_result (w.sample t).old (w.sample t).old.center.2.result
  have g := h.remains (w.active t e)
  rw [Control.put_kind] at g
  exact g

theorem sizes (t : ℕ) (e : t < w.endAt)
    (size : 1 + P (actual a r) + N (actual a r) < x.s.Q) :
    stated (w.sample (t+1)) = N (actual a r) ∧ prefixed (w.sample (t+1)) = P (actual a r) := by
  obtain ⟨g,h⟩ := w.previous t e
  rw [h]
  apply metadata _ _ g (w.clean t e) (wide α _ (w.room t e)).1 (w.active t e)
  rwa [w.level t e]

theorem final (size : 1 + P (actual a r) + N (actual a r) < x.s.Q) :
    stated x = N (actual a r) ∧ prefixed x = P (actual a r) := by
  have h := w.paid
  have k := w.sizes (w.endAt-1) (by omega) size
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ w.endAt),w.reached] at k

theorem response : value x =
    (Nine.bitAt (Nine.rules.write ((actual a r).rules calls)) (ordinal x - (1+P (actual a r)))).toNat := by
  have h := w.paid
  let k := w.endAt-2
  have e : k < w.endAt := by unfold k; omega
  have j : k+1 < w.endAt := by omega
  obtain ⟨g,hg⟩ := w.previous k e
  obtain ⟨f,hf⟩ := w.previous (k+1) j
  have u := written_reply (actual a r) _ f (w.clean _ j) (wide α _ (w.room _ j)).1 (w.active _ j)
  rw [← hf,show k+1+1 = w.endAt by omega,w.reached,reply,hg,
    proper_address _ _ _ (w.clean k e) (wide α _ (w.room k e)).1 (w.active k e),
    w.address k e,← prefix_eq] at u
  exact u

end Sequence
end
end Gacs.Paper.Uniform.Template.Boot
