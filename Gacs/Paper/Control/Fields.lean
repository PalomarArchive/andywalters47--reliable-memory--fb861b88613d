module

public import Gacs.Paper.Control.Local
public import Gacs.Paper.S13.Donor

/-! §§13.1–2 and 20.4. Three independent local field depths, calculated from the same old member ports. The donor guard is the correction of #4073. For Doomed, local Heal must preserve the reserve used at 14.20 and at Finish. A direct Process decision has priority. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level}

def doomTrack (x : D s) : Track Bool := ⟨x.core.val.doomed,x.doomDepth⟩
def growTrack (side : Bool) (x : D s) : Track Bool :=
  ⟨x.core.val.growing side,x.growDepth side⟩

variable (i : Input (S s))

def fieldPort (j : Bool) :=
  observesRear (read i) j ∧ i.center.2.kind = .member ∧ (i.side j).2.kind = .member

scoped instance test_fieldPort (j : Bool) : Decidable (fieldPort i j) := by
  unfold fieldPort; infer_instance

/-- The two-sided distance test at the single nonzero update age. -/
def steady (s : Level) (a : ℕ) :=
  a + delta ≤ s.process ∨ s.process + delta ≤ a

scoped instance test_steady (s : Level) (a : ℕ) : Decidable (steady s a) := by
  unfold steady; infer_instance

/-- Transfer of retirement is switched off: no age is in this phase, so a mark never
spreads from member to member. The marks of a strike then stay inside its 42 pitches, too few for an exit. This additional restriction is separate from the printed stability test. -/
def doomPhase (s : Level) (a : ℕ) :=
  steady s a ∧ s.U ≤ a ∧ a+7*s.Q ≤ s.U

scoped instance test_doomPhase (s : Level) (a : ℕ) : Decidable (doomPhase s a) := by
  unfold doomPhase; infer_instance

def growPhase (s : Level) (a : ℕ) :=
  steady s a ∧ delta ≤ a ∧ a+1 < s.U

scoped instance test_growPhase (s : Level) (a : ℕ) : Decidable (growPhase s a) := by
  unfold growPhase; infer_instance

variable (pick : D s → Track Bool)

def fieldCount (j : Bool) :=
  let x := pick i.center.2
  let y := pick (i.side j).2
  if fieldPort i j ∧ x.field = y.field then count (y.seen j).val.succ else count 1

def grantsBit (j : Bool) :=
  fieldPort i j ∧ ((pick (i.side j).2).seen j).val = healSpan ∧
    ((pick i.center.2).seen (!j)).val < healSpan

scoped instance test_grantsBit (j : Bool) : Decidable (grantsBit i pick j) := by
  unfold grantsBit; infer_instance

def fieldBit :=
  if grantsBit i pick false then (pick (i.side false).2).field
  else if grantsBit i pick true then (pick (i.side true).2).field
  else (pick i.center.2).field

def keepDoom :=
  if doomPhase s (cells i).center.age.val then fieldBit i doomTrack
  else (cells i).center.doomed

/-- Release on observing a matched neighbor in the new period. -/
def relief :=
  cut s (cells i).center.age.val ∧ ∃ j, i.adjacent j = true ∧
    Matched (cells i).center ((cells i).side j) j ∧ ((cells i).side j).age.val = 0

scoped instance test_relief : Decidable (relief i) := by
  unfold relief
  infer_instance

/-- After the last date of a correction a mark can still be cleared, never set: the member reads a matched
unmarked neighbor with a full run of unmarked members behind it, and has no full run on its own other side. The
center also drops a mark in its last two ages if it has no full run of marks on either side. -/
def cleared :=
  (s.U < (cells i).center.age.val+7*s.Q ∧
    ∃ j, grantsBit i doomTrack j ∧ ((cells i).side j).doomed = false) ∨
  (i.center.2.kind = .member ∧ s.U ≤ (cells i).center.age.val+2 ∧ (cells i).center.addr.val = center s ∧
    ∀ j, (i.center.2.doomDepth j).val ≠ healSpan)

scoped instance test_cleared : Decidable (cleared i) := by
  unfold cleared
  infer_instance

/-- Only the head value is cleared. Growth masking still uses keepDoom. -/
def headDoom :=
  if doomPhase s (cells i).center.age.val then fieldBit i doomTrack
  else if i.center.2.kind = .member ∧ ((cells i).center.age.val = 0 ∨ relief i ∨ cleared i) then false
  else (cells i).center.doomed

namespace Lantern
def display (k : Option Bool) (d : D s) : Bool :=
  match k with
  | none => d.core.val.dominant
  | some j => d.core.val.growing j

def weight : Option Bool → ℕ
  | some false => 1
  | some true => 2
  | none => 4

def copy (k : Option Bool) (d : D s) (m n : Bool) :=
  decide ((((d.growDepth m n).val - 1) / weight k) % 2 = 1)

def majority (P : Bool → Bool → Prop) :=
  (P false false ∧ P false true ∧ (P true false ∨ P true true)) ∨
  (P true false ∧ P true true ∧ (P false false ∨ P false true))

instance dm (P : Bool → Bool → Prop) [∀ l r, Decidable (P l r)] :
    Decidable (majority P) := by unfold majority; infer_instance

variable (k : Option Bool)

def admits (side : Bool) :=
  fieldPort i side ∧ majority (fun m n =>
    copy k i.center.2 m n = display k (i.side side).2)

instance da (side : Bool) : Decidable (admits i k side) := by
  unfold admits; infer_instance

def physical :=
  if growPhase s (cells i).center.age.val then
    if admits i k false then display k (i.side false).2
    else if admits i k true then display k (i.side true).2
    else display k i.center.2
  else display k i.center.2

end Lantern

def keepGrow (j : Bool) := Lantern.physical i (some j)

def keepTone := Lantern.physical i none

end
end Gacs.Paper.Control
