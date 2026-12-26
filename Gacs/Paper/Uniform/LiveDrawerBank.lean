module

public import Gacs.Paper.Uniform.LiveDrawerWrite

/-! §19.11. Process the actual count of drawers. Earlier
destinations survive all later writes, and none of the writes
can alter an old source, including the last command's inputs. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Drawer
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N k : ℕ}


variable {r n₀ n₁ n₂ n₃ : ℕ} {y : Wave.Triple s} {side : Option Bool}

def start (s : Level) (n k : ℕ) := n + k*(81*s.Q)

theorem arrive (u : Visit) {a w : ℕ} (c : Command u.s a w) (j : Box u.s) (e : t < u.perDrawer) :
    u.fillBank c (j.val*u.perDrawer + t) = u.doOne c j t := by
  have pos : 0 < u.perDrawer := by omega
  have q : (j.val*u.perDrawer+t)/u.perDrawer = j.val := by
    rw [Nat.mul_comm,Nat.mul_add_div pos,Nat.div_eq_of_lt e,Nat.add_zero]
  have z : (j.val*u.perDrawer+t)%u.perDrawer = t := by
    rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt e]
  simp only [Visit.fillBank,q,z,dite_eq_left j.isLt]

theorem Stock.kept (src : Stock v d x n y) (haveAll : HeldOn v d x n t drawerSafe) :
    Stock v d x t y := by
  constructor
  · intro a
    have z := original a
    have e := z.1
    unfold sourceSlot postSlot Slot.plUpdate at e
    have u : (operand a).1 < 29 := by omega
    have l : drawerSafe (operand a).1 := by unfold drawerSafe;omega
    exact (haveAll.lanes _ u l _ z.2).trans (src.old a)
  intro j q e
  exact (haveAll.lanes postSlot (by decide) (.inr (by decide)) _ (Repair.fitsAt _).1).trans
    (src.post _ _ e)

variable (run : SpanAt v y n (bench p s).drawers (issueDrawers v y))
include run

theorem calls (j : Box s.next) : Block v y (start s.next n j.val) j := by
  apply run.piece
  · have a := Nat.mul_le_mul_right (81*s.next.Q) j.isLt
    rw [Nat.succ_mul] at a
    exact a
  exact fun i t e => arrive (visitAt p s i) _ j e

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

theorem sweeping (src : Stock v d x n y) (small : k ≤ mailCount s.next) :
    Stock v d x (start s.next n k) y ∧
      ∀ j : Box s.next, j.val < k →
        tray v d x (start s.next n k) resultSlot (baseAt j) = selectedWord v y j := by
  induction k with
  | zero =>
    simp only [start,Nat.zero_mul,Nat.add_zero]
    exact ⟨src,fun _ e => by omega⟩
  | succ k ih =>
    have old := ih (by omega)
    let a : Box s.next := ⟨k,small⟩
    have block : Block v y (start s.next n k) a := calls run a
    have saved := safeOn h reads md cd room block (fun i t _ =>
      gatherPart (targetOrder v y) a i p.setup t)
    have eq : start s.next n (k+1) = start s.next n k + 81*s.next.Q := by
      rw [start,start,Nat.succ_mul,Nat.add_assoc]
    rw [eq]
    refine ⟨old.1.kept saved,?_⟩
    intro j e
    rcases (Nat.le_of_lt_succ e).eq_or_lt with b|b
    · have same : j = a := Fin.ext b
      rw [same]
      exact write h reads md cd room block old.1
    exact (preserved h reads md cd room block (show j ≠ a by
      intro f;exact b.ne (congrArg Fin.val f))).trans (old.2 _ b)

theorem allWritten (src : Stock v d x n y) (j : Box s.next) :
    tray v d x (n+(bench p s).drawers) resultSlot (baseAt j) = selectedWord v y j :=
  (sweeping run h reads md cd room src le_rfl).2 j j.isLt


end
end Gacs.Paper.Uniform.Live.Systematic.Drawer
