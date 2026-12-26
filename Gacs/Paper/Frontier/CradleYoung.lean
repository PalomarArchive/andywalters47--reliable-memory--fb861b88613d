module

public import Gacs.Paper.Frontier.CradleSprout

/-! A side donor may be sampled at a different time. Rewind its last switch before charging a whole lower dwell of age. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}
open SelfOrg Nineteen Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ} {r : Stage p δ} {k : ℕ}

theorem young : YoungGoal := by
  intro p δ j y t k init small g early on
  induction k generalizing y t with
  | zero =>
    intro live
    obtain ⟨r,_,d,_⟩ := previous init g.here on (fun h => live.2 h.1)
    have := FirstHue.before early d
    simp at this
  | succ k ih =>
    by_cases first : Control.firstRead (j.data y t)
    · exact fun live => (live.2 first.1).elim
    obtain ⟨r,q,d,qt,pr,old,step⟩ := previous init g.here on first
    have prev : Young (j.inputAt y q).center.2 k := by
      rw [old]
      exact ih (by omega) (g.slide (by simp) (le_self_add.trans d)) (FirstHue.before early d) pr
    have a : (j.inputAt y q).center.2.kind ≠ .vac := by
      rw [old]
      exact (p.present _ _).mp pr
    have hush : ∀ b, (j.inputAt y q).adjacent b = true →
        Permission ((j.inputAt y q).side b).2 (!b) (k+1) := by
      intro b adj
      by_cases alive : ((j.inputAt y q).side b).2.kind.live
      · obtain ⟨here,eq⟩ := Stage.nearby adj
        rw [eq] at alive ⊢
        let z := Ten.shift y b j.M.B
        have near : |z-y| ≤ (j.M.B:ℤ) := by cases b <;> simp [z,Ten.shift]
        have sub := g.slide near qt
        obtain ⟨v,u,dv,_,pv,side,don⟩ := previous init sub.here here (fun h => alive.2 h.1)
        have base := ih (by omega) (g.slide near ((le_self_add.trans dv).trans qt))
          (FirstHue.before early (dv.trans qt)) pv
        apply posted (k:=k) (show k+1 < j.s.U by omega) _ _ don alive
        · rw [side]; exact base
        · rw [side]; exact (p.present _ _).mp pv
      rw [step.clean b alive]
      exact .inl rfl
    by_cases lat : (j.inputAt y q).center.2.kind = .latent
    · intro live
      have eq := step.head live.1
      have born := copied lat hush (change_latent _ step.clean lat) (step.kind ▸ live)
      exact ⟨step.kind.trans born.1,(congrArg (fun x => x.age.val) eq).le.trans born.2⟩
    exact kept (show k+1 < j.s.U by omega) prev ⟨a,lat⟩ step


end
end Gacs.Paper.Frontier.Cradle.Splice

