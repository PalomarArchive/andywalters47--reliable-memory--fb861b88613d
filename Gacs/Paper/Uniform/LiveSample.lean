module

public import Gacs.Paper.Uniform.LivePins

/-! I → F. A scalar old operand is a real read of one
bounded register on one of three cells. Hidden sources and
indices past the physical terminals both read zero. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Template
open scoped Classical
noncomputable section

namespace Access

theorem emptyLine (z : View) (i : ℕ) (h : Ribbon.count ≤ i) : lines z i = false := by
  have n : ¬i < Ribbon.count := by omega
  have g : ¬i < Slot.boxes := by
    unfold Slot.boxes
    unfold Ribbon.count at h
    omega
  have a : i ≠ Ribbon.cpt := by unfold Ribbon.count at h; unfold Ribbon.cpt; omega
  have b : i ≠ Ribbon.rand := by unfold Ribbon.count at h; unfold Ribbon.rand; omega
  have c : i ≠ Ribbon.color := by unfold Ribbon.count at h; unfold Ribbon.color; omega
  have d : i ≠ Ribbon.adj false := by unfold Ribbon.count at h; change i ≠ 131; omega
  have e : i ≠ Ribbon.adj true := by unfold Ribbon.count at h; change i ≠ 132; omega
  simp [lines,feed,Ribbon.stored,n,g,a,b,c,d,e]

variable (m : ℕ) (j : Spot)

def terminal (i : ℕ) : Flag m 80 (fun x => lines (faceAt j x) i) := by
  by_cases h : i < Ribbon.count
  · let e := Flag.choose (Flag.yes (Flag.bit (d:=66) (i == Ribbon.adj true)))
      (atAdj m j true) (Flag.bit false)
    let a := Flag.choose (Flag.yes (Flag.bit (d:=68) (i == Ribbon.adj false)))
      (atAdj m j false).widen e
    let b := Flag.choose (Flag.yes (Flag.bit (d:=70) (i == Ribbon.color))) (color m j).widen a
    let c := Flag.choose (Flag.yes (Flag.bit (d:=72) (i == Ribbon.rand))) (retainedHere m j).widen b
    let d := Flag.choose (Flag.yes (Flag.bit (d:=74) (i == Ribbon.cpt))) (digit m j).widen c
    exact (Flag.choose (Flag.yes (Flag.bit (d:=76) (Ribbon.stored i))) (tap m j ⟨i,h⟩).widen d).widen
  exact (Flag.bit false).change
    (by intro t _; dsimp only; rw [emptyLine _ _ (by omega)])

def raw (t : Sample) (a : Ref) := lines (faceAt a.1 t) a.2

def sensedBit (t : Sample) (a : Ref) :=
  if absent (sees t) a then false else raw t a

end Access

namespace Link
variable {m : ℕ} {a : Sample → Ref} (q : Link m 216 a)
open Access

def inputAt (j : Spot) : Flag m 223 (fun t => lines (faceAt j t) (a t).2) :=
  Flag.scan q.index (fun i t => lines (faceAt j t) i)
    (fun i => (terminal m j i).widen) Ribbon.count (fun t i h => emptyLine _ i h)

def input : Flag m 227 (fun t => Access.raw t (a t)) :=
  let w := Flag.choose (Flag.yes q.direction).widen (q.inputAt (some true)) (q.inputAt (some false))
  (Flag.choose (Flag.yes q.peer).widen w (q.inputAt none).widen).change (by
    intro t _
    dsimp only [Access.raw]
    cases (a t).1 with
    | none => rfl
    | some b => cases b <;> rfl)

def sample : Flag m 229 (fun t => sensedBit t (a t)) :=
  Flag.choose (Flag.yes q.hidden).widen (Flag.bit false) q.input

end Link
end
end Gacs.Paper.Uniform.Live
