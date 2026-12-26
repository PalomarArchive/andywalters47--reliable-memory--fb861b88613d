module

public import Gacs.Paper.Uniform.EvalCommit
public import Lane22.Signal

/-! I → F, 19.6 and 19.7. Two complete copies of a
deterministic answer suffice even with one arbitrary panel.
The retirement vote reads the dying flag and both high
Kind bits of each copy before taking the majority. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Eval
open Nine Twelve Frontier
open scoped Classical
noncomputable section

theorem two (g : Fin 3 → Bool) (v : Bool) (bad : Fin 3) (h : ∀ r, r ≠ bad → g r = v) :
    count g = v := by
  fin_cases bad
  · rw [count,h 1 (by decide),h 2 (by decide)]
    cases v <;> cases g 0 <;> rfl
  · rw [count,h 0 (by decide),h 2 (by decide)]
    cases v <;> cases g 1 <;> rfl
  · rw [count,h 0 (by decide),h 1 (by decide)]
    cases v <;> cases g 2 <;> rfl

variable {u : Level} (d : Control.D u)

def marked : Control.Decision :=
  ⟨!Control.retainVote d,d.approval,d.core.val.color⟩

theorem check : vacant (expected d) = !Control.retainVote d := rfl

theorem counted (p : Panel) (bad : Fin 3)
    (e : ∀ r, r ≠ bad → ∀ l, p (r,l) = expected d l) :
    decision p = marked d := by
  unfold decision marked
  congr 1
  · apply two _ _ bad
    intro r rgood
    rw [show read p r = expected d from funext (e r rgood)]
    exact check d
  · funext j
    exact two _ _ bad (fun r h => e r h (.ask j))
  exact two _ _ bad (fun r h => e r h .ink)

variable (M : Computer) {α : Type} [Fintype α] [Nonempty α]
  (b : Adjunct α) (f : Feeder) (s : Table.Spare) (x : Sample)

theorem elected (h : Proper M (Buffer α) x) (t : lastAge x) (bad : Fin 3)
    (e : ∀ r, r ≠ bad → ∀ l, panel M α .center x.blur (r,l) = expected d l) :
    (Table.output (write M b f s) x).1.result = marked d :=
  (count_step M b f s x h t).trans (counted d _ bad e)

end
end Gacs.Paper.Uniform.Template.Eval
