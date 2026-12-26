module

public import Gacs.Paper.Uniform.LiveColony

/-! §§14.6, 19.7. A continuing lower colony needs nonvacancy
of its simulated output. This follows even for a latent upper
centre when both raw adjacencies are true. A masked-off side
cannot authorize clearing because its visible letter is vacant. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Thirteen Seventeen Template Frontier Access
open scoped Classical Template.Eval Control
noncomputable section

def Kept (z : Sample) : Prop := (Control.step z.s z.old).kind ≠ .vac ∧ z.data.center.2.1.kind ≠ .vac

theorem Kept.of_live {z : Sample} (a : Boot.live z) : Kept z := by
  have f := (Control.with_result z.old z.old.center.2.result).remains a
  rw [Control.put_kind] at f
  exact ⟨f,a.1⟩

theorem Kept.adjacent {z : Sample} (c : z.data.center.2.1.kind ≠ .vac)
    (adj : ∀ j, z.data.adjacent j = true) : Kept z := by
  by_cases lat : z.data.center.2.1.kind = .latent
  · let i := Control.masked z.old
    have no : ¬Control.clears i := by
      rintro ⟨j,off,ok⟩
      by_cases on : (z.old.side j).2.kind.live
      · have yes : i.adjacent j = true := by
          change (if z.old.center.2.kind ≠ .vac ∧ (z.old.side j).2.kind.live then
            z.old.adjacent j else false) = true
          rw [ite_eq_left ⟨c,on⟩]
          exact adj j
        exact Bool.false_ne_true (off.symm.trans yes)
      have er : i.side j = Control.vac z.s := ite_eq_right on
      exact ok.1.1 (by rw [er]; rfl)
    have u : i.center.2.kind ≠ .vac := c
    have l : i.center.2.kind = .latent := lat
    refine ⟨?_,c⟩
    change (Control.update i).kind ≠ .vac
    rw [Control.update,Control.commit_kind,Control.change,ite_eq_right u,ite_eq_left l]
    rw [Control.dormant, ite_eq_right no]
    split
    · split
      · exact fun h => by cases h
      split
      · exact fun h => by cases h
      exact u
    assumption
  exact Kept.of_live ⟨c,lat⟩

end
end Gacs.Paper.Uniform.Live.Desk.Wave
