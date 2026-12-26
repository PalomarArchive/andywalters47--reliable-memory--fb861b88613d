module

public import Gacs.Paper.S20.OriginColor

/-! Consumer F to E. Separate what
20.6 has to deliver about actual arms
and paths from what 21.8 infers about
the resulting color controllers. -/

@[expose] public section

namespace Gacs.Paper.Twenty

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} {c : ℝ} (q : Scheme b) (w : Sample b)
    (n : ℕ) (x : ℤ) (a : ℕ) (ink : Ink (q.read n))

def entered :=
  ∀ z r, SelfOrg.across b.plan (n+1) (SelfOrg.centered b.plan n x) z →
    SelfOrg.recent b.plan (n+1) a r →
    standing (q.read n) (hist (scheme q) n w) z r → arrival q w n x r

def defended :=
  ∀ y t, SelfOrg.across b.plan n x y →
    SelfOrg.recent b.plan n (due b.plan n a) t → live q w n t y →
      Origin q w n x a ink y t

def Swept :=
  ∀ u t, downward w n u t → controlledUp (scheme q) w n u t →
    entered q w n u t ∧ defended q w n u t ink

/-- A recorded paint is displayed at a
present cell, with exactly the physical
projections of that cell. -/
theorem shown_letter {y : ℤ} {t : Time} {d : Paint}
    (k : see (shown (scheme q)) n w y t = some d) :
    live q w n t y ∧ d = visible q w n y t := by
  rw [see_hist,Layer.paint] at k
  split at k
  · rename_i p
    exact ⟨p,(Option.some.inj k).symm⟩
  contradiction

/-- Meeting in a lower colony work
period and the ancestry of each relevant
lower cell imply both required parts of
the two-arm conclusion. -/
theorem attribution (k : Swept q w n ink) : arms (scheme q) w n := by
  intro u t d e z r v j
  obtain ⟨l,h⟩ := k u t d e
  have low := (shown_letter q w (n+1) j.2.2).1
  have m := (covered (q.read n) _ (grid q w n) (x := z) (v := r)).mpr low
  refine ⟨arm_crossing q w n u t j.2.1 (l z r j.1 j.2.1 m),?_⟩
  intro y b₀ d₀ p f read
  obtain ⟨i,rfl⟩ := shown_letter q w n read
  exact rooted q w n u t ink (h y b₀ p f i)

end
end Gacs.Paper.Twenty
