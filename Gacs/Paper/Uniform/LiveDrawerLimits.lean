module

public import Gacs.Paper.Uniform.LiveDrawerFired

/-! §19.11. Every requested operand comes either from a real
old argument or from the first post. Even the last drawer fits
without an implicit extra copy field. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Drawer
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N k : ℕ}


variable {r n₀ n₁ n₂ n₃ : ℕ} {y : Wave.Triple s} {side : Option Bool}

def sourceSlot (k : ℕ) := 8 ≤ k ∧ k ≤ 10 ∨ k = postSlot

theorem original (a : LaneSource s.next) :
    sourceSlot (operand a).1 ∧ Repair.enough s.next (operand a).2 := by
  refine ⟨.inl ?_,Recover.space a.2⟩
  change 8 ≤ Live.home a.1 ∧ Live.home a.1 ≤ 10
  rw [whereAt]
  have := ordinal a.1
  unfold Slot.arg;omega

def defined (s : Level) (c : Circuit) :=
  ∀ k < 3, ∀ t, c.args k = some t → sourceSlot t.1 ∧ Repair.enough s t.2

theorem simple {s : Level} (a : Operand) (q : sourceSlot a.1 ∧ Repair.enough s a.2) :
    defined s (single a) := by
  intro k _ t e
  dsimp only [single] at e
  split at e
  · cases e; exact q
  contradiction

theorem twice (a b : LaneSource s.next) (x : Bool) :
    defined s.next (double (operand a) (operand b) x) := by
  intro k _ t e
  dsimp only [double] at e
  split at e
  · cases e;exact original a
  split at e
  · cases e;exact original b
  contradiction

theorem gateBound (j : Box s.next) (op : LaneOp s.next) :
    defined s.next (fromGate j op) := by
  cases op with
  | identity => exact simple _ (original (none,j))
  | fill b => intro k _ t e;cases e
  | copy a => exact simple _ (original a)
  | xor a b => exact twice a b true
  | and a b => exact twice a b false
  | vote a b c =>
    intro k _ t e
    cases e
    exact original _

theorem available (j : Box s.next) {n w : ℕ} (c : Command s.next n w) :
    defined s.next (circuit c j) := by
  unfold circuit
  split
  · exact simple _ ⟨.inr rfl,(Repair.fitsAt _).1⟩
  cases c.peer j with
  | some q => exact simple _ (original (some q.1,q.2))
  | none => exact gateBound _ _

theorem suitable (j : Box s.next) {n w : ℕ} (c : Command s.next n w)
    (e : k < 3) {a : Operand} (chosen : (circuit c j).args k = some a) :
    FromTo s.next a.1 (Slot.toUpdate k) a.2 0 := by
  obtain ⟨g,u⟩ := available j c k e _ chosen
  unfold sourceSlot postSlot Slot.plUpdate at g
  exact ⟨by omega,by unfold Slot.toUpdate;omega,by unfold Slot.toUpdate;omega,u,
    (Repair.fitsAt _).1⟩


end
end Gacs.Paper.Uniform.Live.Systematic.Drawer
