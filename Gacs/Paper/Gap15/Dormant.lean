module

public import Gacs.Paper.Gap15.Short

/-! G → 15.16 and 15.12. Recover the dark interval from the recipient timer after a real crossing. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D}
    {x : ℤ} {a u v : Time} {d : ℕ}

/-- Projections of a consecutive passive invocation in a
latent recipient. Killing and vacancy cannot save countdown
credit. Separate clocks can be used for Heal and Grow. -/
structure Dormant (A : Scene s S D) (d : ℕ) where
  wait : S → Counter d
  hidden : ∀ y, (A.F y).kind = .latent → A.M.L.present y ∧ y ∈ A.M.L.latent
  update : ∀ v w, permittedWrite A v w → (A.F w).kind = .latent →
    wait w = loaded d ∨ ((A.F v).kind = .latent ∧
      ∃ j, wait w = (waitStep j (wait v)).2)

/-- The state immediately before a tested switch is the
center letter of a permitted write even for a new latent birth. -/
theorem priorWrite (g : Ground A) (z : switch A.h x u)
    (e : Seven.nextSwitch A.h x u v) (f : A.M.L.present (A.h x v))
    (k : tested A ⟨x,v⟩) (p : Fourteen.guard A.M A.h x v true) :
    permittedWrite A (A.h x u) (A.h x v) := by
  have r := g.regular.right
  apply prior_legal r e
  by_cases b : A.M.L.present (A.h x u)
  · exact permitted g.tests r g.regular.finite z e b (arm_self _ p)
  exact valid_birth A g.tests k ⟨f,_,⟨u,e.1,fun _ l h => throughout r e l.le h⟩,b⟩

def dark (A : Scene s S D) (x : ℤ) (a b : Time) :=
  ∀ y ∈ Set.Icc a b, ¬seenLetter A.M.L (A.h x y)

namespace Dormant
variable (w : Dormant A d)

/-- Any partial countdown away from the reset value comes
from a preceding latent record, and spends at most one tick. -/
theorem previous {b c : S} (h : permittedWrite A b c) (f : (A.F c).kind = .latent)
    (l : (w.wait c).val < d) :
    (A.F b).kind = .latent ∧ (w.wait b).val ≤ (w.wait c).val+1 := by
  rcases w.update b c h f with e|⟨v,j,e⟩
  · rw [e] at l
    exact False.elim (lt_irrefl d l)
  have b' := (w.wait b).isLt
  refine ⟨v,?_⟩
  rw [e]
  unfold waitStep
  split_ifs <;> simp only [loaded] <;> omega

/-- Recover a full stretch of earlier invisible occupancy from
one low passive count. Every tick is paid by a tested lower dwell.
No assumption is needed about how many times the site was reset
during this interval. -/
theorem dim (g : Ground A) (r : switch A.h x a) (h : a ≤ v)
    (clean : ∀ i ∈ Set.Ioc a v, switch A.h x i →
      tested A ⟨x,i⟩ ∧ Fourteen.guard A.M A.h x i true)
    (reset : (A.F (A.h x a)).kind = .latent → w.wait (A.h x a) = loaded d)
    (z : switch A.h x v) (f : (A.F (A.h x v)).kind = .latent)
    (n : ℕ) (bound : n + (w.wait (A.h x v)).val ≤ d) :
    ∃ b, a ≤ b ∧ b+(n:Time)*A.M.P.lower ≤ v ∧ dark A x b v := by
  induction n generalizing v with
  | zero =>
    refine ⟨v,h,by simp,?_⟩
    rintro y ⟨l,u⟩ b
    rw [le_antisymm u l] at b
    exact b.2 (w.hidden _ f).2
  | succ n ih =>
    have e : a < v := by
      rcases h.eq_or_lt with e|e
      · subst v
        rw [reset f] at bound
        simp [loaded] at bound
      exact e
    obtain ⟨i,y,m,k⟩ := prior g.regular.finite (zero_le.trans_lt e) z
    have ai := k _ e r
    obtain ⟨t,p⟩ := clean _ ⟨e,le_rfl⟩ z
    have b := priorWrite g y m (w.hidden _ f).1 t p
    obtain ⟨l,c⟩ := w.previous b f (by omega)
    obtain ⟨b,ab,q,h₀⟩ := ih ai (fun j u => clean j ⟨u.1,u.2.trans m.1.le⟩) y l (by omega)
    have pay := lower g.tests y m (w.hidden _ l).1 (own_guard _ p)
    refine ⟨b,ab,?_,?_⟩
    · rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact (add_le_add_left q _).trans pay
    rintro j ⟨bj,jv⟩ s'
    rcases le_or_gt j i with u|u
    · exact h₀ j ⟨bj,u⟩ s'
    rcases jv.eq_or_lt with h₁|h₁
    · rw [h₁] at s'
      exact s'.2 (w.hidden _ f).2
    rw [throughout g.regular.right m u.le h₁] at s'
    exact s'.2 (w.hidden _ l).2

end Dormant

end
end Gacs.Paper.Gap15
