module

public import Gacs.Paper.Gap15.CycleLine

/-! §19.7 → §17.2. Read the real vote bits once at each Process entry. Corruption of one whole vote is allowed at that read. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Turn.Powered

open Twelve Thirteen Frontier Gacs.Paper.Uniform Uniform.Template
open Strong (Word)
open scoped Classical
noncomputable section

variable {s : Level} {a : Upper.Sizes} {t : ℕ} {b : Bool} {x : ℤ}

/-- Two different banks each carry some nonzero bit of Kind.
This does not require equality of either the bits or the two words. -/
def Present (p : Eval.Panel) := ∃ i : Fin 3, ∀ r : Fin 3, r ≠ i →
  ∃ k : Fin 3, p (r,.kind k) = true

theorem Present.live {p : Eval.Panel} (o : Present p) :
    (Eval.decision p).doomed = false := by
  obtain ⟨i,v⟩ := o
  have f (r : Fin 3) (h : r ≠ i) : Eval.vacant (Eval.read p r) = false := by
    obtain ⟨k,e⟩ := v r h
    fin_cases k <;> simp at e <;> simp [Eval.vacant,Eval.read,e]
  change Nine.vote _ _ _ = false
  fin_cases i
  · simp [Nine.vote,f 1 (by decide),f 2 (by decide)]
  · simp [Nine.vote,f 0 (by decide),f 2 (by decide)]
  · simp [Nine.vote,f 0 (by decide),f 1 (by decide)]

variable {α : Type} [Fintype α] [Nonempty α] (g : Eval.Adjunct α)

/-- The compiled agent, including the ordinary lower Cpt
update and the literal computation of the three-way vote. -/
def agent (c : Boot.Suffix) (h : Boot.Higher) :=
  Boot.agent g c h

def panel (α : Type) [Fintype α] [Nonempty α] (z : Line s a) (x : ℤ) :=
  Eval.panel Uniform.device α .center (view z x).blur

theorem Sound.decision {z : Line s a} (o : Sound b z t)
    (c : Boot.Suffix) (h : Boot.Higher) (x : ℤ) :
    (Table.output (agent g c h) (view z x)).1.result =
      if clockAt s.next (seat s.next x) t + 1 = s.next.process
      then Eval.decision (panel α z x) else (z x).2.1.result := by
  have m : (Template.next (view z x)).kind ≠ .vac := by
    rw [(o.next_member x).here]
    decide
  rw [Table.result _ _ (o.clean x) m]
  change Eval.commit Uniform.device α (view z x).blur = _
  have u : Eval.age (view z x).blur = clockAt s.next (seat s.next x) t := (o.clock x).age
  rw [Eval.commit]
  by_cases g : clockAt s.next (seat s.next x) t + 1 = s.next.process
  · rw [ite_eq_left g,ite_eq_left (show Eval.lastAge (view z x).blur by rw [Eval.lastAge,u]; exact g)]
    rfl
  rw [ite_eq_right g,ite_eq_right (show ¬Eval.lastAge (view z x).blur by rw [Eval.lastAge,u]; exact g)]
  rfl

/-- No vote assumption is needed on the intervening 131
calls of Process, nor at any other age. -/
theorem Sound.proceed {z : Line s a} (o : Sound b z t)
    (c : Boot.Suffix) (h : Boot.Higher) (r : ℤ → Bool)
    (votes : ∀ x k, t+1 = arrival s.next (seat s.next x) k → Present (panel α z x)) :
    Sound b (fun x => (r x,Table.output (agent g c h) (view z x))) (t+1) := by
  refine ⟨o.next_row _ r,?_⟩
  intro x born
  dsimp only
  rw [o.decision g]
  by_cases e : clockAt s.next (seat s.next x) t = s.next.process
  · rw [ite_eq_right (by omega)]
    exact o.latch x e
  obtain ⟨p,k,w⟩ := entering born e
  rw [ite_eq_left p]
  exact (votes x k w).live

end
end Gacs.Paper.Seventeen.Turn.Powered
