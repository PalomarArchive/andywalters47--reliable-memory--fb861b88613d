module

public import Ports.Judge

/-! CLAUDE_1, 24 December 2026. §§8.6, 17.2. **The decision on a calm stretch**, exact for all cells. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow}
    {i k n A : ℕ} {t σ a b u v lo hi : Time} {M : j.L.S → Memory}


variable {c d : Time}

/-- A calm stretch, as a site whose repair is over from the start. -/
theorem Ascent.calm_site (z : Ascent e i σ) (room : 400000000 ≤ j.s.plan.R) (M : j.L.S → Memory) (cd : c ≤ d) (top : d < σ)
    (from' : e.u ≤ a) (gap : a+3000*j.s.high ≤ c) (dry : ¬risk e a d) :
    ∃ S : Site e σ i M c d, S.w = j.s.Q ∧ S.c = c :=
  ⟨z.siteCalm room M cd top from' gap dry,by dsimp only [Ascent.siteCalm],by dsimp only [Ascent.siteCalm]⟩

/-- **The exact decision on a calm stretch**, for every cell of the row. -/
theorem Ascent.calm_judged (z : Ascent e i σ) (room : 400000000 ≤ j.s.plan.R) (cap : captures j.r j.h e.y e.u)
    (wide : 1000*(Curtain.radius+1000) ≤ j.s.Q) {M : j.L.S → Memory} (S : Site e σ i M c d) (calm : S.c = c) (cd : c ≤ d) (top : d < σ)
    (warm : e.u+62000000*j.s.high ≤ c) (opens : ∀ k < j.s.Q, heightAt j e.y k c < A) {V : ℕ → Time → Bool → Thread}
    (fair : Honest e M V) (law : S.Law V A) :
    (∀ k < j.s.Q, Verdict.Strand (Set.Icc c d) (heightAt j e.y k) (fun t => M (j.h (point j e.y k) t)) (S.call k)) ∧
    (S.a+S.w < A → ∀ k < j.s.Q, ∀ u ∈ Set.Icc c d, ∀ v, S.call k u v → heightAt j e.y k u = Verdict.gate j.s.Q A 7 →
      ((M (j.h (point j e.y k) v)).latch.receiving = true ↔ (M (j.h (point j e.y k) u)).latch.receiving = true ∧
        ∃ y < j.s.Q, ∃ t ∈ Set.Icc c d, A ≤ heightAt j e.y y t ∧ heightAt j e.y y t ≤ Verdict.gate j.s.Q A 7 ∧
          (M (j.h (point j e.y y) t)).narrow 18 = true)) := by
  have facts := (S.struck z room cap wide cd top warm opens fair law).last
  have exact' := @Verdict.Struck.exact_after _ _ _ _ (S.struck z room cap wide cd top warm opens fair law)
  constructor
  · intro k on
    have x := facts k on
    change Verdict.Strand (Set.Icc S.c d) _ _ _ at x
    rw [calm] at x
    exact x
  intro past k on u hu v call now
  have x := exact' past on (u:=u) (v:=v) (by change u ∈ Set.Icc S.c d; rw [calm]; exact hu) call now
  refine x.trans (and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨y,hy,t,ht,p⟩
    change t ∈ Set.Icc S.c d at ht
    rw [calm] at ht
    exact ⟨y,hy,t,ht,p⟩
  rintro ⟨y,hy,t,ht,p⟩
  exact ⟨y,hy,t,(by change t ∈ Set.Icc S.c d; rw [calm]; exact ht),p⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
