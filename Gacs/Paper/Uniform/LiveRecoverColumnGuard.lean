module

public import Gacs.Paper.Uniform.LiveRecoverFresh

/-! §§13.3,19.1. The field stack at 112–127 runs simultaneously across all actual columns. Its sweeps and field shifts never read through another field boundary. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Tree
open Gacs.Strong (Word)
open Twelve RS Parity
variable {d n t k m i j : ℕ}
set_option synthInstance.maxSize 1024

open Parity.Pulse
variable {w z g : ℕ} {u : Expr}

theorem opGuard (o : Op) (pos : 0 < w) (live : inScope o) (g : ℕ) :
    ∀ z, Pulse.safe w (Op.run w g o z) := by
  apply Pulse.combine _ (fun _ => Pulse.idle)
  cases o with
  | load k a =>
    have h : Stack k := live
    intro z i e
    apply Pulse.solo (a:=a.read g i) e rfl (stackOwn h)
    cases a with
    | box r => exact ⟨rfl,r.owned,by have := r.small;exact ne_of_lt (this.trans_le h.1)⟩
    | _ => trivial
  | inv k =>
    have h : Stack k := live
    rw [Op.body,reciprocalInto]
    apply Pulse.combine (Pulse.transfer (stackOwn h) (by unfold own denominator;omega)
      (by have := h.1;unfold denominator;omega))
    exact Pulse.combine (reciprocalFresh pos) (Pulse.transfer
      (by unfold own inverse;omega) (stackOwn h) (by have := h.1;unfold inverse;omega))
  | join k flag =>
    have h : Stack k ∧ Stack (k+1) := live
    have high := h.1.1
    cases flag
    · rw [Op.body,flipInto]
      apply Pulse.combine _ (Pulse.transfer (by unfold own denominator;omega)
        (stackOwn h.1) (by unfold denominator;omega))
      intro z i e
      exact Pulse.solo (a:=.xor (none,k+1) (none,k)) e rfl (by unfold own denominator;omega)
        ⟨⟨rfl,stackOwn h.2,by change k+1 ≠ 88;omega⟩,
          ⟨rfl,stackOwn h.1,by change k ≠ 88;omega⟩⟩
    intro z
    exact invokeFresh (productWith k) pos (stackOwn h.1) (by change 82 ≠ k;omega)
      (fun _ => ⟨rfl,stackOwn h.2,by change k+1 ≠ 80;omega⟩)
      (fun _ => ⟨rfl,stackOwn h.1,by change k ≠ 81;omega⟩)

theorem localGuard (pos : 0 < w) (h : u.height ≤ 16) :
    Pulse.safe w (schedule w g (u.emit 112) z) := by
  rw [schedule,Test.Album.play,Test.stagesOf]
  cases a : (u.emit 112)[z / Parity.charge w]? with
  | none => exact Pulse.idle
  | some o =>
    exact opGuard o pos (stackFit le_rfl (by change 112+u.height ≤ 128;omega)
      (List.mem_of_getElem? a)) _ _

theorem allGuard (n : ℕ) (h : u.height ≤ 16) (z : ℕ) :
    Pulse.safe (n*w) (columns w (u.emit 112) z) := by
  intro i f
  have pos : 0 < w := Nat.pos_of_ne_zero (by rintro rfl;simp at f)
  have g := (Nat.div_lt_iff_lt_mul pos).mpr f
  have room := Nat.mul_le_mul_left w g
  rw [Nat.mul_succ,Nat.mul_comm w n] at room
  conv => arg 2;rw [← Nat.div_add_mod i w]
  apply Pulse.window room _ (localGuard pos h (g:=i/w) (z:=z)) (Nat.mod_lt _ pos)
  intro a l
  rw [columns,Nat.mul_add_div pos,Nat.div_eq_of_lt l,Nat.add_zero,Nat.mul_add_mod,
    Nat.mod_eq_of_lt l]

end Gacs.Paper.Uniform.Live.Recover.Tree

