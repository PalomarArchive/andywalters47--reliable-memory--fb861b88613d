module

public import Gacs.Paper.S17.Approach
public import Gacs.Paper.Gap15.PriorDark

/-! Lemma 14.18 → 17.2. A preexisting latent recipient inside
the damaged interval can carry a malformed passive counter.
Use an actual earlier visible site to force a reset, or retain
the already invisible interval without any reset premise. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground tested)
open Gap15 (Dormant holdsUntil Vacated)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {u t : Time}

def twoBack (A : Scene s S D) (x : ℤ) (u : Time) :=
  ∀ b, u < b+2*A.M.P.upper → b ≤ u → switch A.h x b →
    tested A ⟨x,b⟩ ∧ guard A.M A.h x b true

/-- A due latent recipient has been hidden for two upper
periods before its read, even without a trusted earlier
death, birth, or counter. -/
theorem preceding (w : Dormant A p₁) (g : Ground A) (check : twoBack A x u)
    (latent : (A.F (A.h x u)).kind = .latent)
    (low : (w.wait (A.h x u)).val = 1)
    (held : holdsUntil A x u t) (clock : A.M.P.upper ≤ 2*A.M.P.lower) :
    ∀ i, u < i+2*A.M.P.upper → i < t → ¬seenLetter A.M.L (A.h x i) := by
  intro i early late v
  rcases le_or_gt u i with z|z
  · rw [held i ⟨z,late⟩] at v
    exact v.2 (w.hidden _ latent).2
  have old : (A.F (A.h x i)).kind ≠ .latent := fun e => v.2 (w.hidden _ e).2
  obtain ⟨b,ib,bu,sw,k,earlier⟩ := firstExit g.regular.right g.regular.finite
    (P := fun y => (A.F y).kind ≠ .latent) z.le old (not_not.mpr latent)
  have e₀ := check b (early.trans_le (add_le_add_left ib.le _)) bu sw
  obtain ⟨c,c₀,c₁,_⟩ := prior g.regular.finite (zero_le.trans_lt ib) sw
  have e₁ : (A.F (A.h x c)).kind ≠ .latent := by
    rcases le_or_gt c i with f|f
    · rwa [←throughout g.regular.right c₁ f ib]
    exact earlier c f.le c₁.1
  have q := Gap15.priorWrite g c₀ c₁ (w.hidden _ (not_not.mp k)).1 e₀.1 e₀.2
  have fresh : w.wait (A.h x b) = loaded p₁ :=
    (w.update _ _ q (not_not.mp k)).resolve_right (fun a => e₁ a.1)
  have k₀ : Vacated w x b u :=
    ⟨g,sw,bu,fun _ d => check _ (early.trans_le (add_le_add_left (ib.trans d.1).le _)) d.2,
      fun _ => fresh⟩
  exact (k₀.cover latent low held clock).2 i early late v

end
end Gacs.Paper.Seventeen
