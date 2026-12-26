module

public import Gacs.Paper.Gap15.Dormant

/-! G → 14.18 → 15.16. Recover a missing visible port before a genuine member activation. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D}
    {x : ℤ} {a u v t : Time} {d : ℕ}

/-- Local tests after a particular departure. The elementary
death assignment must reset a latent recipient at that departure. -/
structure Vacated (w : Dormant A d) (x : ℤ) (a u : Time) : Prop where
  ground : Ground A
  start : switch A.h x a
  earlier : a ≤ u
  clean : ∀ i ∈ Set.Ioc a u, switch A.h x i →
      tested A ⟨x,i⟩ ∧ Fourteen.guard A.M A.h x i true
  reset : (A.F (A.h x a)).kind = .latent → w.wait (A.h x a) = loaded d

variable {w : Dormant A d}

/-- A countdown seen from inside a dwell already paid the
full price through the last switch. Its invisibility extends to
the entire last dwell, including the actual date of the read. -/
theorem Vacated.dim (q : Vacated w x a u)
    (f : (A.F (A.h x u)).kind = .latent)
    (n : ℕ) (bound : n + (w.wait (A.h x u)).val ≤ d)
    (held : holdsUntil A x u t) :
    ∃ b, a ≤ b ∧ b+(n:Time)*A.M.P.lower ≤ u ∧
      ∀ i ∈ Set.Ico b t, ¬seenLetter A.M.L (A.h x i) := by
  obtain ⟨v,k,p,e,y⟩ := latest q.ground.regular.right q.ground.regular.finite x u
  have av := y _ q.earlier q.start
  have prior : ∀ i ∈ Set.Ioc a v, switch A.h x i →
      tested A ⟨x,i⟩ ∧ Fourteen.guard A.M A.h x i true :=
    fun i b => q.clean i ⟨b.1,b.2.trans k⟩
  have all := w.dim q.ground q.start av prior q.reset p (by rwa [← e]) n (by rwa [← e])
  obtain ⟨b,ab,h,m⟩ := all
  refine ⟨b,ab,h.trans k,?_⟩
  rintro i ⟨bi,it⟩ visible
  rcases le_or_gt i v with z|z
  · exact m i ⟨bi,z⟩ visible
  have eq : A.h x i = A.h x u := by
    rcases le_or_gt u i with j|j
    · exact held i ⟨j,it⟩
    by_contra d'
    obtain ⟨r,o,w',p'⟩ := change_between q.ground.regular.right j.le (Ne.symm d')
    exact o.not_ge ((y _ w' p').trans z.le)
  rw [eq] at visible
  exact visible.2 (w.hidden _ f).2

/-- A due passive Heal therefore hides the future child for
two upper periods before the read, with no extra lag assumption. -/
theorem Vacated.cover {w : Dormant A p₁} (q : Vacated w x a u)
    (f : (A.F (A.h x u)).kind = .latent)
    (fires : (w.wait (A.h x u)).val = 1)
    (held : holdsUntil A x u t) (clock : A.M.P.upper ≤ 2*A.M.P.lower) :
    a+2*A.M.P.upper ≤ u ∧
    ∀ i, u < i+2*A.M.P.upper → i < t → ¬seenLetter A.M.L (A.h x i) := by
  obtain ⟨b,h,k,m⟩ := q.dim f 4 (by rw [fires]; decide) held
  have e : 2*A.M.P.upper ≤ (↑(4:ℕ):Time)*A.M.P.lower := by
    push_cast
    exact (mul_le_mul_of_nonneg_left clock zero_le).trans_eq (by ring)
  have y := (add_le_add_right e b).trans k
  exact ⟨(add_le_add_left h _).trans y,fun i z v =>
    m _ ⟨(lt_of_add_lt_add_right (y.trans_lt z)).le,v⟩⟩

end
end Gacs.Paper.Gap15
