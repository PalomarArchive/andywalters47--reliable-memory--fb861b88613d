module

public import Gacs.Paper.Uniform.LiveSame23
public import Gacs.Paper.Uniform.LiveReaderProcess

/-! §19.11. A nonshared pin acted upon by its own local codec instruction is independent of current drawer operations, peers, crossing and advance status. The output reads old scalar memory. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Caller
open Twelve Thirteen Seventeen Template Systematic
open scoped Classical Template.Eval Control
noncomputable section
variable {s : Level} {p : Access.Plan} {i : Ten.Input View}

open Parity Parity.Pulse Parity.Pulse.BusRun
open Systematic.ReadBack Twenty
variable {w : Visit} {n k t r : ℕ}

namespace Last

def draw (q : Task) :=
  (q.pending.map fun u => scalarJob u (Recover.Receiver.program u).narrow).getD {}

def driver (q : Task) (k : ℕ) (a : Act) :=
  (draw q).move k = none ∧ (draw q).action k = a

theorem spare {q : Task} (pos : 0 < k) (free : Recover.Tree.Reserved k)
    (clean : ∀ u, q.pending = some u → u.scope.number ≠ 7)
    (f : Scalar.spare q k) : driver q k .keep := by
  unfold driver draw
  cases h : q.pending with
  | none => exact ⟨rfl,rfl⟩
  | some u => exact (Recover.Receiver.protectedAt (clean u h) free pos (f _ h)).2

inductive Local : Act → Prop where
  | keep : Local .keep
  | copy {j : ℕ} : j < Slot.boxes → Local (.copy (none,j))
  | fill {b : Bool} : Local (.fill b)

def old (m : Thread) (k : ℕ) (a : Act) := actBit (fun v => m v.2) (m k) a

theorem wire (i : Ten.Input View) (q : Task) (base : Orders) (seen : Bool → Bool)
    (pos : k < Slot.boxes) (safe : sharedSlot k = false) {a : Act} (loc : Local a)
    (d : driver q k a) :
    weave i (visible (narrowRow base ((q.pending.map Recover.Receiver.program).getD {}) q.pending) seen) k =
      old i.center.old.narrow k a := by
  have sel : narrowRow base ((q.pending.map Recover.Receiver.program).getD {}) q.pending =
      Live.merge (mirror base) (draw q) := by
    unfold narrowRow draw
    cases q.pending <;> rfl
  have g : Ribbon.stored k = true := decide_eq_true (Or.inl pos)
  rw [sel]
  cases loc with
  | keep => simp [weave,g,Live.visible,Live.merge,mirror,d.1,d.2,screen,safe,old,actBit]
  | fill => simp [weave,g,Live.visible,Live.merge,mirror,d.1,d.2,screen,old,actBit]
  | @copy j on =>
    have l : Ribbon.stored j = true := decide_eq_true (Or.inl on)
    simp [weave,g,Live.visible,Live.merge,mirror,d.1,d.2,screen,old,actBit,copyShown,absent,
      lines,atSide,feed,l]

/-- Before the Process age no site is inside the protection window. -/
theorem early (cfg : Live.Config) {s : Level} (i : Ten.Input View)
    (lo : i.center.head.age < s.process) :
    ¬(Protection.begin (⟨s,i.center.head.addr,cfg.setup⟩ : Visit) ≤ i.center.head.age ∧
      i.center.head.age < Protection.endAt (⟨s,i.center.head.addr,cfg.setup⟩ : Visit)) :=
  fun t => lo.not_ge (le_trans (Nat.le_add_right _ _) t.1)

/-- Outside the protection window. Inside it the narrow rail is the protected arm. -/
theorem call (cfg : Live.Config) (s : Level) (i : Ten.Input View) (cross advance : Bool)
    (out : ¬(Protection.begin (⟨s,i.center.head.addr,cfg.setup⟩ : Visit) ≤ i.center.head.age ∧
      i.center.head.age < Protection.endAt (⟨s,i.center.head.addr,cfg.setup⟩ : Visit)))
    (pos : k < Slot.boxes) (safe : sharedSlot k = false) {a : Act} (loc : Local a)
    (d : driver (selected s cfg i) k a)
    (mine : (k < 4 ∨ (8 ≤ k ∧ k < 10) ∨ 19 ≤ k) ∨ s.compute ≤ i.center.head.age := by
      exact .inl (by decide)) :
    (issueWith Recover.Receiver.program s cfg i cross advance).mail.narrow k =
      old i.center.old.narrow k a := by
  have raw : (issueWith Recover.Receiver.program s cfg i cross advance).mail.narrow k =
      (rawIssue Recover.Receiver.program s cfg i cross advance).mail.narrow k := by
    rcases mine with m|m
    · exact Gacs.Paper.Uniform.Live.Deck23.issue_other _ _ _ _ _ _ _ _ m
    · rw [Gacs.Paper.Uniform.Live.Deck23.issue_late _ _ _ _ _ _ _ m]
  rw [raw]
  dsimp only [rawIssue]
  rw [Protection.outside out]
  exact wire i (selected s cfg i) _ _ pos safe loc d

end Last

end
end Gacs.Paper.Uniform.Live.Caller

