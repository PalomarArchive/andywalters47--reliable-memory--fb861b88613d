module

public import Gacs.Paper.Uniform.LiveDrawerBlock

/-! §19.11. Execute all operand transfers of a drawer. A missing
operand leaves its input lane unconstrained. Subsequent transfers
leave every previously selected input alone. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Drawer
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N k : ℕ}


variable {r n₀ n₁ n₂ n₃ : ℕ} {y : Wave.Triple s} {side : Option Bool}

def sample (v : Literal p m) (d : Seed s) (x : ℤ) (n : ℕ) (a : Operand) :=
  tray v d x n a.1 a.2

def obtained (v : Literal p m) (y : Wave.Triple s) (d : Seed s) (x : ℤ)
    (n : ℕ) (j : Box s.next) (k : ℕ) :=
  HeldOn v d x n (atInput s.next n k) sourceSlot ∧
    ∀ l < k, ∀ a, (circuit (targetOrder v y) j).args l = some a →
      tray v d x (atInput s.next n k) (Slot.toUpdate l) 0 = sample v d x n a

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

variable {j : Box s.next} (run : Block v y n j)
include run

theorem loadInput (e : k < 3) :
    HeldOn v d x (atInput s.next n k) (atInput s.next n (k+1))
      (fun b => b ≠ Slot.toUpdate k) ∧
      ∀ a, (circuit (targetOrder v y) j).args k = some a →
        tray v d x (atInput s.next n (k+1)) (Slot.toUpdate k) 0 =
          sample v d x (atInput s.next n k) a := by
  have q := firstLeg run e
  unfold pulling at q
  rw [Drawer.next]
  cases z : (circuit (targetOrder v y) j).args k with
  | none =>
    rw [z] at q
    have idle : Interval v y (atInput s.next n k) (20*s.next.Q) (fun _ => none) := q
    exact ⟨(heldIdle h reads md cd room idle).limit (fun _ _ _ => trivial), fun _ a => by cases a⟩
  | some a =>
    rw [z] at q
    have lim := suitable j _ e z
    have f : Interval v y (atInput s.next n k) (20*s.next.Q)
        ((cross s.next a.1 (Slot.toUpdate k) a.2 0 false).run s.next) := q
    have k₀ := movedRest h reads md cd room lim f
    refine ⟨k₀.limit (fun _ _ e _ => e),?_⟩
    intro b y
    cases y
    exact movedLow h reads md cd room lim f

theorem accumulated (e : k ≤ 3) : obtained v y d x n j k := by
  induction k with
  | zero =>
    simp only [obtained,atInput,offset,Nat.zero_mul,Nat.add_zero]
    exact ⟨HeldOn.same _ _ _ _ _, fun _ z => by omega⟩
  | succ k ih =>
    have prior := ih (by omega)
    have result := loadInput h reads md cd room run e
    refine ⟨prior.1.next (result.1.limit ?_),?_⟩
    · unfold sourceSlot Slot.toUpdate postSlot Slot.plUpdate; intros;omega
    intro l b a src
    rcases (Nat.le_of_lt_succ b).eq_or_lt with rfl|r
    · have input := available j _ _ e a src
      refine (result.2 a src).trans ?_
      exact prior.1.lanes a.1 (by have := input.1;unfold sourceSlot postSlot Slot.plUpdate at this;omega)
        input.1 _ input.2
    exact (result.1.lanes _ (by unfold Slot.toUpdate;omega)
      (show Slot.toUpdate l ≠ Slot.toUpdate k by unfold Slot.toUpdate;omega)
      _ (Repair.fitsAt _).1).trans (prior.2 l r a src)

theorem collected : Collected (sample v d x n) (bank v d x (n+60*s.next.Q))
    (circuit (targetOrder v y) j) := by
  have haveAll := (accumulated h reads md cd room run (k:=3) le_rfl).2
  intro k e a g
  have date : atInput s.next n 3 = n+60*s.next.Q := by unfold atInput offset;omega
  rw [bank,Nat.mod_eq_of_lt e,← date]
  exact haveAll _ e a g


end
end Gacs.Paper.Uniform.Live.Systematic.Drawer
