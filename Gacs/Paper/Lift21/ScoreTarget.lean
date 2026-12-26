module

public import Gacs.Paper.Lift21.ScorePrice

/-! The same conditional implication to the reviewed Strong.Target from the scored alternative to D. All inputs from F and G are unchanged. -/

@[expose] public section

namespace Gacs.Paper.Lift21
open MeasureTheory Eleven SelfOrg Nineteen
open scoped Classical ENNReal
noncomputable section
variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Orbit b) {F : ∀ k, Fields u k}

theorem scoreTrails (a : Margins c b.plan) (l : LocalTransport u m)
    (g : ScoredDevelopment m u F) : ScoreTrails m u := by
  intro k y
  obtain ⟨p,⟨run⟩⟩ := g.pursue k y
  refine ⟨p.draws,p.apart_draws,?_⟩
  intro w e
  by_cases v : arrived u w k y
  · exact Or.inl (completed m u k y a e v l (g.advance k y w e v) (g.origins k y w e v))
  · exact Or.inr (scored m u k y (F k) w run e ⟨e,v⟩)

theorem scoredTarget : ScoredTargetGoal := by
  intro mass
  apply target_of_implementation
  intro d hd
  obtain ⟨g,a,q,v,k,r⟩ := mass d hd
  have l (t : Trial g d) := (r t).2.1
  have z (t : Trial g d) := Twenty.copies_present q v t (r t).1
  refine ⟨g,a.ready,scheme q,fun t => Twenty.clean q v t k (r t).1,fun t => (z t).1,l,
    fun t => (z t).2,?_⟩
  exact fun t paidFor => scoreTransfer t (scheme q) hd a.ready a.enough
    paidFor (copies_pay (scheme q) t (z t).1) (scoreTrails t (scheme q) a (l t) (r t).2.2)

end
end Gacs.Paper.Lift21

