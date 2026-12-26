module

public import Mine.CleanHold
public import Gacs.Paper.S17.Relight.ChargePorts

/-! What can kill a clean member: only a thin side. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {a t w : Time}

/-- A member that was clean at date a and is lost within 1,549,000 dwells,
without having read a higher load while covered, either finished its period
or was purged: it lacked support on one side and had at most 21 pitches
behind it on the other. Being next to a hole is never enough. -/
theorem clean_loss (run : MemberRun j.A x a t)
    (short : t ≤ a+((1549000:ℕ):Time)*j.s.high)
    (load : (j.fields.repair (j.h x a)).healing.val = 0)
    (old : (j.fields.repair (j.h x a)).decaying = false)
    (timer : j.fields.delay (j.h x a) = loaded markDelay)
    (dry : ∀ w ∈ Set.Icc a t, ¬((j.fields.repair (j.h x w)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h x w)).age.val))
    (calm : ∀ w r, PhysicalRead j.A x w r → r ∈ Set.Ioc a t →
      ¬anyExposed (readAt j.fields x w) → ¬Fourteen.higher (readAt j.fields x w))
    (act : PhysicalRead j.A x t w) (lost : ¬member j.A x w) :
    (Control.ending (j.readControl x t) ∧
      (Control.cells (j.readControl x t)).center.doomed = true) ∨
    ∃ side, ¬supportsAt (Control.cells (j.readControl x t)) side ∧
      ((j.readControl x t).center.2.depth (!side)).val ≤ delta := by
  have m := run.live t ⟨run.first,le_rfl⟩
  have k₀ : (j.readControl x t).center.2.kind = .member := m
  have cold := clean_hold run short load old timer dry calm
  rcases departure (j.physical (atTime j.h t) x _ act.called) m lost with done|⟨_,_,why⟩
  · exact .inl done
  rcases why with ⟨side,blocked,_,thin|kind|final⟩|⟨hot,_⟩
  · exact .inr ⟨side,blocked,thin⟩
  · exact (kind k₀).elim
  · exact (dry t ⟨run.first,le_rfl⟩ final).elim
  exact Bool.noConfusion (cold.2.symm.trans hot)

end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.clean_loss
