module

public import Gacs.Paper.Uniform.LiveRecoverTapeGuard

/-! §19.1. The arithmetic phase cannot alter stored input, prior argument registers, or the reserved live band 108–111. This holds pulse by pulse, even before any execution or literal theorem. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Tree
open Gacs.Strong (Word)
open Twelve RS Parity
variable {d n t k m i j : ℕ}
set_option synthInstance.maxSize 1024

variable {w l : ℕ} {a : Register} {u : Expr}
def Reserved (k : ℕ) := k < 80 ∨ 108 ≤ k ∧ k < 112
def Still (k : ℕ) (f : Job) := ∀ z i, (f z i).action k = .keep

theorem Still.join {f g : Job} (h : Still k f) (b : Still k g) :
    Still k (thenJob n f g) := by
  intro z i;rw [thenJob];split
  · exact h _ _
  exact b _ _

theorem Still.place {dst src : ℕ} (q : k ≠ dst) : Still k (Parity.place src dst) :=
  fun _ _ => other _ q

theorem Still.play {α : Type} {p : α → Job} {seq : List α}
    (step : ∀ o ∈ seq, Still k (p o)) : Still k (Test.Album.play w p seq) := by
  intro z i
  rw [Test.Album.play,Test.stagesOf]
  cases b : seq[z/w]? with
  | none => rfl
  | some o => exact step o (List.mem_of_getElem? b) _ _

theorem Reserved.outside (h : Reserved k) : External k := by
  unfold Reserved at h
  unfold External carrier result Slot.boxes;omega

theorem Reserved.away (h : Reserved k) (a : Register) : k ≠ a.val := by
  unfold Reserved at h
  have := a.property
  omega

theorem Reserved.arithmetic (h : Reserved k) : Still k (applyTo w a u) := by
  apply Still.join _ (Still.place (h.away a))
  intro z i
  apply Still.play (seq:=u.emit 112) (p:=Op.run w (i/w)) (w:=Parity.charge w) _ z (i%w)
  intro o e r j
  apply Op.still
  · unfold Op.passive Keeps left sum Slot.boxes denominator inverse
    unfold Reserved at h;omega
  have e' := Expr.floor e
  unfold Reserved at h;omega

theorem Reserved.travel (h : Reserved k) : Still k (distribute n w a) := by
  apply Still.join (fun _ _ => sweep_keeps h.outside _ _ _ _ _ _)
  apply Still.join (Still.place (h.away pending))
  apply Still.join _ (Still.place (h.away a))
  intro _ _
  rw [Parity.normalize]
  split <;> exact sweep_keeps h.outside _ _ _ _ _ _

theorem Reserved.tape (h : Reserved k) (p : Tape) : Still k (p.emit n w) := by
  induction p with
  | empty => exact fun _ _ => rfl
  | collect _ => exact h.travel
  | localOp _ _ => exact h.arithmetic
  | join _ _ ih ik => exact ih.join ik

theorem Reserved.raw (h : Reserved k) : Still k (rawJob w n l) :=
  Still.join (fun _ _ => other _ (h.away received)) (h.tape _)

end Gacs.Paper.Uniform.Live.Recover.Tree

