module

public import Gacs.Paper.Uniform.Edit

/-! I → Upper.emit. Initialize an isolated germ, a passive
wait, or a vanished letter. Dependent proof fields on an
activation may justify legal outputs, but never supply values
to the expression. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Frontier
open Control (Edit)
open scoped Classical Control
noncomputable section

def initialTimer : Block 1 (fun _ => Binary.timer p₁) (fun _ => fresh p₁) :=
  Num.lit (numberOf (Binary.timer p₁) (fresh p₁))

def startHead : Block 74 (fun x => Binary.head x.s)
    (fun x => (Control.seedCell x.seen).val.toHead) :=
  HeadView.pack (d := 54) _ {
    kind := Rank.pure .germ
    addr := middle.widen
    age := Num.lit 0
    color := (headIn none).color
    doomed := Bit.pure false }

def seed : Block 92 (fun x => Binary.cell x.s)
    (fun x => (Control.seedCell x.seen).val) :=
  CellView.pack (d := 66) _ {
    head := startHead
    growing := fun _ => Bit.pure false
    creating := fun _ => Bit.pure false
    size := Num.lit 1
    dominant := Bit.pure false
    stageStart := Num.lit 0
    stageEnd := ratio.widen.rename (by
      intro x; change x.s.plan.R = 0+x.s.plan.R*1; simp)
    frozen := Signed.lit 0 }

def germ : Change 92 (fun x => Control.germStart x.seen) :=
  ⟨seed,initialTimer.widen,Num.lit p₁,Num.lit 0⟩

def disappear : Change 38 (fun x => Control.disappear x.s) :=
  ⟨blankCell,initialTimer.widen,Num.lit p₁,Num.lit 0⟩

def waiting : Change 68 (fun x => Control.waiting x.seen) :=
  ⟨(recIn none).core.widen,(watchIn none).death,
    (tick (fun x => x.seen.center.2.passive) (Bit.pure true) (localIn none).passive).widen,
    Num.lit 0⟩

def pending : Change 68 (fun x =>
    ⟨x.seen.center.2.core,x.seen.center.2.death,loaded p₁,0⟩) :=
  ⟨(recIn none).core.widen,(watchIn none).death,Num.lit p₁,Num.lit 0⟩

namespace Change
variable {d : ℕ} {p : Sample → Prop} {f g : Sample → ℕ} {v : ∀ x : Sample, Edit x.s}

def byCases (c : Gate d p) (t : Num d f) (b : Num d g) {r : Sample → ℕ}
    (yes : ∀ x, p x → r x = f x) (no : ∀ x, ¬p x → r x = g x) : Num (d+2) r :=
  (choose c t b).rename (by
    intro x
    by_cases h : p x
    · rw [ite_eq_left h]; exact (yes x h).symm
    rw [ite_eq_right h]; exact (no x h).symm)

/-- The raw cell, delay and count computed on all inputs supply
the accepted branch. The predicate and all four values must have
fixed code even where the activation is not legal. -/
def guarded (r : ∀ x : Sample, Edit x.s) (c : Gate d p)
    (trial : ∀ x : Sample, Cell x.s) (u : Block d (fun x => Binary.cell x.s) trial)
    {n : Sample → ℕ} (m : Num d n) (b : Change d v)
    (yes : ∀ x, p x → (r x).core.val = trial x ∧ (r x).death = fresh p₁ ∧
      (r x).passive = loaded p₁ ∧ (r x).healing.val = n x)
    (no : ∀ x, ¬p x → r x = v x) (positive : 0 < d) : Change (d+2) r where
  core := byCases c u b.core
    (fun x h => congrArg (numberOf (Binary.cell x.s)) (yes x h).1)
    (fun x h => congrArg (fun a : Edit x.s => numberOf (Binary.cell x.s) a.core.val) (no x h))
  death := byCases c (initialTimer.widen positive) b.death
    (fun x h => congrArg (numberOf (Binary.timer p₁)) (yes x h).2.1)
    (fun x h => congrArg (fun a : Edit x.s => numberOf (Binary.timer p₁) a.death) (no x h))
  passive := byCases c ((Num.lit p₁).widen (d := 1) positive) b.passive
    (fun x h => congrArg Fin.val (yes x h).2.2.1)
    (fun x h => congrArg (fun a : Edit x.s => a.passive.val) (no x h))
  healing := byCases c m b.healing (fun x h => (yes x h).2.2.2)
    (fun x h => congrArg (fun a : Edit x.s => a.healing.val) (no x h))

end Change
end
end Gacs.Paper.Uniform.Template
