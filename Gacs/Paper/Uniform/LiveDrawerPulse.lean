module

public import Gacs.Paper.Uniform.LiveDrawerEmit

/-! §19.11. The single gate age block repeats the same local
operation on exactly its assigned subinterval. The three physical
inputs do not change between the first and last calls. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Drawer
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k z : ℕ}


variable {r n₀ n₁ n₂ n₃ : ℕ} {y : Wave.Triple s} {side : Option Bool}
variable {op : Act}

def bank (v : Literal p m) (d : Seed s) (x : ℤ) (n k : ℕ) :=
  tray v d x n (Slot.toUpdate (k%3)) 0

abbrev Slice (s : Level) := Fin (Fabric.span s.next)

structure Pulse (v : Literal p m) (y : Wave.Triple s) (n : ℕ) (op : Act) : Prop where
  acts : ∀ ℓ < s.next.Q, LocalCopy.active s.next (n+ℓ) ∧
    ∀ j : Slice s, installs (issuedAt v y (0+j.val : ℕ) (n+ℓ))
      (Repair.modify Slot.updated op) ∧ Simple p (issuedAt v y (0+j.val : ℕ) (n+ℓ))

theorem Pulse.atTime (u : Pulse v y n op) (j : Slice s)
    (lo : date s.next (0+j.val : ℕ) n ≤ t)
    (hi : t < date s.next (0+j.val : ℕ) (n+s.next.Q)) :
    ∃ e, LocalCopy.active s.next e ∧
      (installs (issuedAt v y (0+j.val : ℕ) e) (Repair.modify Slot.updated op) ∧
        Simple p (issuedAt v y (0+j.val : ℕ) e)) ∧
      LocalCopy.during s.next (0+j.val : ℕ) e t := by
  let k := (t-date s.next (0+j.val : ℕ) n)/132
  have b : k < s.next.Q := by unfold k;unfold date at *;omega
  exact ⟨_,(u.acts k b).1,(u.acts k b).2 j,
    by unfold LocalCopy.during k;unfold date at *;omega⟩

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

variable (u : Pulse v y n op) (j : Slice s)
    (lo : date s.next (0+j.val : ℕ) n ≤ t)
    (hi : t < date s.next (0+j.val : ℕ) (n+s.next.Q))
include u j lo hi

theorem previous (k : ℕ) :
    Repair.point v d x (0+j.val : ℕ) t (Slot.toUpdate (k%3)) =
      atAge v d x (0+j.val : ℕ) n (Slot.toUpdate (k%3)) := by
  induction t,lo using Nat.le_induction with
  | base => rfl
  | succ t a ih =>
    obtain ⟨_,phase,⟨call,_⟩,g⟩ := u.atTime j a (by omega)
    have diff : Slot.toUpdate (k%3) ≠ Slot.updated := by unfold Slot.toUpdate Slot.updated;omega
    exact (railRest h reads md cd room (subcolumn (Repair.fitsAt _).1 j) phase call g
      (k:=Slot.toUpdate (k%3)) (by unfold Slot.toUpdate;omega) (ite_eq_right diff)).trans
      (ih (by omega))

theorem arguments :
    actualBank room (d.pack v x t (0+j.val : ℕ)) =
      fun k => bank v d x n k ∘ (fun b => Fabric.address s.next (j,b)) := by
  funext k
  have b : Slot.toUpdate (k%3) < 30 := by unfold Slot.toUpdate;omega
  have e := previous h reads md cd room u j lo hi k
  rw [Repair.observed _ _ _ _ _ room b] at e
  have y := congrFun (Fabric.unpack s.next
    (fun j => atAge v d x (0+j.val : ℕ) n (Slot.toUpdate (k%3)))) j
  exact e.trans y.symm


end
end Gacs.Paper.Uniform.Live.Systematic.Drawer
