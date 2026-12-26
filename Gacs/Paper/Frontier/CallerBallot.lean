module

public import Gacs.Paper.Frontier.CallerResult

/-! §19.7 → §20.2. Every legal one-site call uses its own previous panel. In particular the final repeated call with old age Process−1 re-votes. A repeated call at Process preserves the decision. The latter is what the transition at Process reads. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}


variable {g : Goal} {K : ℕ} {v : Literal p 128} (a : Assembly.Sized g K v)
    {δ : ℝ} (j : Stage a.design δ)
    {x y : j.L.S}
    (act : Ten.allowed j.M.L j.M.Tr x y)
    (occupied : (j.cell y).2.kind ≠ .vac)
include act occupied

theorem recorded : carried a.frame j.n x y := by
  obtain ⟨i,rfl,z⟩ := act
  exact wrote (P:=a.frame) (v:=v) (n:=j.n) rfl z occupied

theorem ballot (last : (j.cell x).2.core.val.age.val + 1 = j.s.process) :
    (j.cell y).2.result = Live.decision (bank a.frame j.n x).votes := by
  have h := recorded a j act occupied
  unfold carried result at h
  exact h.trans (ite_eq_left last)

theorem preserved (off : (j.cell x).2.core.val.age.val + 1 ≠ j.s.process) :
    (j.cell y).2.result = (j.cell x).2.result := by
  have h := recorded a j act occupied
  unfold carried result at h
  exact h.trans (ite_eq_right off)

theorem process (now : (j.cell x).2.core.val.age.val = j.s.process) :
    (j.cell y).2.result = (j.cell x).2.result :=
  preserved a j act occupied (by rw [now];omega)

theorem doom (last : (j.cell x).2.core.val.age.val + 1 = j.s.process) :
    (j.cell y).2.result.doomed =
      Live.elect (fun r => Live.vacant ((bank a.frame j.n x).votes.localBits r)) := by
  rw [ballot a j act occupied last]
  rfl


end
end Gacs.Paper.Frontier.Caller

