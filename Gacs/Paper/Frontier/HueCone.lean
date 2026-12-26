module

public import Gacs.Paper.Frontier.HuePrior

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace FirstHue
open Control Stage
set_option maxHeartbeats 820000
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {t q : Time} {k : ℕ}

/-- Each advertised direction is justified by its writer's last
switch. The cone spends one column and one full lower dwell together. -/
theorem quietAt (big : 2*SelfOrg.cost ≤ p.plan.R) (init : j.startBirth)
    (small : k ≤ 3000) (g : cone j y k t)
    (early : t < ((k+1:ℕ):Time)*j.s.low) (on : j.present y t) :
    Quiet (j.data y t) k := by
  induction k generalizing y t with
  | zero =>
    intro live
    obtain ⟨r,_,d,_⟩ := previous init g.here on (fun h => live.2 h.1)
    have := before early d
    simp at this
  | succ k ih =>
    by_cases first : Control.firstRead (j.data y t)
    · exact fun live => (live.2 first.1).elim
    obtain ⟨r,q,d,qt,pr,old,step⟩ := previous init g.here on first
    have prev : Quiet (j.inputAt y q).center.2 k := by
      rw [old]
      exact ih (by omega) (g.slide (by simp) (le_self_add.trans d)) (before early d) pr
    have a : (j.inputAt y q).center.2.kind ≠ .vac := by
      rw [old]
      exact (p.present _ _).mp pr
    have hush : Hushed (j.inputAt y q) := by
      intro b adj
      by_cases alive : ((j.inputAt y q).side b).2.kind.live
      · obtain ⟨here,eq⟩ := Stage.nearby adj
        rw [eq] at alive ⊢
        let z := Ten.shift y b j.M.B
        have near : |z-y| ≤ (j.M.B:ℤ) := by cases b <;> simp [z,Ten.shift]
        have sub := g.slide near qt
        obtain ⟨v,u,dv,_,pv,side,don⟩ := previous init sub.here here (fun h => alive.2 h.1)
        have base := ih (by omega) (g.slide near ((le_self_add.trans dv).trans qt))
          (before early (dv.trans qt)) pv
        apply silence (k:=k) big (by omega) _ _ don alive
        · rw [side]; exact base
        · rw [side]; exact (p.present _ _).mp pv
      rw [step.clean b alive]
      rfl
    exact (updateQuiet big (by omega) prev a step ((p.present _ _).mp on) hush).1

end FirstHue

end
end Gacs.Paper.Frontier
