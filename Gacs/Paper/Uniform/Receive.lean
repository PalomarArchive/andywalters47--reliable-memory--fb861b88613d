module

public import Gacs.Paper.Uniform.Trial

/-! I → Upper.emit. The six possible nonmember activations all
use this branch. Nonadjacency removes the old obstacle. An
invalid adjacent proposal falls back to starting a germ. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Frontier
open scoped Classical Control
noncomputable section

def failed (j : Bool) (x : Sample) :=
  if x.seen.adjacent j then Control.germStart x.seen else Control.disappear x.s

def rejection (j : Bool) : Change 94 (failed j) :=
  Change.branch (adj j).yes.widen germ disappear.widen

def permitted (j : Bool) (k : Kind) (x : Sample) :=
  x.seen.adjacent j ∧ inRange j x ∧
    Twelve.legal (trial j k x).toHead ∧ Fourteen.compatible (site (some j) x) j k

def receive (j : Bool) (k : Kind) (x : Sample) :=
  Control.receive x.seen j k (Control.germStart x.seen)

theorem trial_eq (j : Bool) (k : Kind) (x : Sample) (b : inRange j x) :
    trial j k x = animate (Control.cells x.seen).center ((Control.cells x.seen).side j) k
      ⟨Control.slot x.seen j,b⟩ := by
  unfold trial trialAddress
  rw [dite_eq_left b]
  rfl

theorem accept_eq (j : Bool) (k : Kind) (x : Sample) (h : permitted j k x) :
    (receive j k x).core.val = trial j k x ∧
      (receive j k x).death = fresh p₁ ∧ (receive j k x).passive = loaded p₁ ∧
      (receive j k x).healing.val = 0 := by
  obtain ⟨a,b,c,t⟩ := h
  rw [trial_eq j k x b] at c ⊢
  have v := And.intro c t
  unfold receive Control.receive
  simp only [a,ite_true]
  erw [dite_eq_left b]
  erw [dite_eq_left v]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem reject_eq (j : Bool) (k : Kind) (x : Sample) (h : ¬permitted j k x) :
    receive j k x = failed j x := by
  unfold receive Control.receive failed
  by_cases a : x.seen.adjacent j = true
  · rw [ite_eq_left a,ite_eq_left a]
    by_cases b : inRange j x
    · erw [dite_eq_left b]
      dsimp only
      refine dite_eq_right (fun v => h ⟨a,b,?_,v.2⟩)
      rw [trial_eq j k x b]
      exact v.1
    exact dite_eq_right b
  rw [ite_eq_right a,ite_eq_right a]

def receiver (j : Bool) (k : Kind) (other : k ≠ .member := by decide) : Change 102 (receive j k) :=
  Change.guarded (receive j k) ((accepts j k).widen (k := 100))
    (trial j k) (proposed j k other) (Num.lit 0) (rejection j).widen
    (accept_eq j k) (reject_eq j k) (by decide)

end
end Gacs.Paper.Uniform.Template
