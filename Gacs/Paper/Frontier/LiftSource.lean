module

public import Gacs.Paper.Frontier.LiftLiteral
public import Gacs.Paper.Frontier.LiftStart
public import Gacs.Paper.Frontier.LiftWord

/-! §19.13. Each of the two actual preparation pins is overwritten
regardless of the old scratch and mail. A missing left input gives
zero. At address zero the color comes directly from the local cell. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Start.LiftSlot
open Twelve Thirteen Gacs.Paper.Uniform Live Live.Parity
open Strong (Word)
open scoped Classical
noncomputable section
variable {s : Level} {t i n r : ℕ} {b : Bool}
open Ribbon Height
set_option maxRecDepth 3200
set_option maxHeartbeats 900000
open Live.Recover
variable {v : Visit} {z : ℕ} {x : Ten.Input View}

def input (x : Ten.Input View) (i : ℕ) :=
  if i = 0 then x.center.color
  else if (x.side false).head.live then (x.side false).old.narrow Systematic.relay else false

def tag (s : Level) (i t : ℕ) : Need := ⟨s,i,t,.color,false,.color,whole Slot.util⟩

def firing (o : Orders) (x : Ten.Input View) (z : Orders) :=
  weave x (Live.visible (Live.merge (mirror o) z) (fun j => (x.side j).head.live))

private theorem left (x : Ten.Input View) (old : Bool) :
    actBit (fun r => lines (atSide x r.1) r.2) old
      (screen (fun j => (x.side j).head.live) (.copy (some false,Systematic.relay))) =
      if (x.side false).head.live then (x.side false).old.narrow Systematic.relay else false := by
  rw [screened]
  simp only [actBit,absent,Option.any_some]
  by_cases e : (x.side false).head.live = true
  · simp only [e,Bool.not_true,Bool.false_eq_true,ite_false,ite_true];rfl
  have v : (x.side false).head.live = false := Bool.eq_false_iff.mpr e
  simp only [v,Bool.not_false,Bool.false_eq_true,ite_false,ite_true]

private theorem pick (o : Orders) (x : Ten.Input View) (j : ℕ) (d e : Bool) :
    let f := Emergence.forward j
    let a := firing o x ((write Systematic.relay f).act Header.prepared
      (if d then .fill true else if e then f else .fill false))
    a Systematic.relay = input x j ∧
    a Header.prepared = (if d then true else if e then input x j else false) := by
  intro f a
  cases j with
  | zero =>
    cases d <;> cases e <;> exact ⟨rfl,rfl⟩
  | succ j =>
    have h := left x (x.center.old.narrow Systematic.relay)
    have v := left x (x.center.old.narrow Header.prepared)
    cases d <;> cases e
    · exact ⟨h,rfl⟩
    · exact ⟨h,v⟩
    · exact ⟨h,rfl⟩
    exact ⟨h,rfl⟩

theorem prep (o : Orders) (x : Ten.Input View) (j t : ℕ) :
    let a := firing o x (Emergence.start (tag s j t))
    a Systematic.relay = input x j ∧
    a Header.prepared = LiftDigits.bit s.next j (input x j) := by
  have p := pick o x j (LiftDigits.bit s.next j false) (LiftDigits.bit s.next j true)
  exact ⟨p.1,p.2.trans (LiftDigits.choose s.next j (input x j))⟩

end
end Gacs.Paper.Frontier.Start.LiftSlot
