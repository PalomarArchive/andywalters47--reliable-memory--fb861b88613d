module

public import Gacs.Paper.Control.Dormant

/-! The single deterministic control step for §§12–17 and the head of 19.12. All parallel components read one old masked triple, including the charged handover and both death delays. The separate program proof must realize the payload and decision data used here. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level}

/-- On the branch where 14.3 and 15.1 run together, the longer
Die cannot retire the letter before the shorter one. Store its first
countdown in the range from the fast remaining service up to p₂. -/
def D.slow (d : D s) : Timer p₂ :=
  ⟨false,⟨max d.slowWait.val (Fourteen.left d.death),by
    have t := (Fourteen.range d.death (by decide)).2
    have p : p₁ = 132 := rfl
    have q : p₂ = 2838 := rfl
    have b := d.slowWait.isLt
    omega⟩⟩

variable (i : Input (S s))

def slowStep :=
  (waitStep (decide (marksKill i)) i.center.2.slow.wait).2

def writeCore (x : goodCell s) : goodCell s :=
  let y := x.val
  let l := i.center.2.kind.live
  let c : Cell s := {y with
    creating := if l then onFace i else y.creating
    frozen := if i.center.2.kind = .member then (freezeStep i).pin
      else if l then Fourteen.blank else y.frozen}
  ⟨c, x.property⟩

def continuing (e : Edit s) := i.center.2.kind.live ∧ e.kind.live

scoped instance test_continuing (e : Edit s) : Decidable (continuing i e) := by
  unfold continuing
  infer_instance

/-- §14.5, §16.4. At the activation read an extension is one pitch
farther out at its parent's age. It starts on the same pending phase as
a failed inward March test. No other first phase or reload changes. -/
def startMarch (k : Kind) : Counter p₁ :=
  if armSeed k then Seventeen.halfway else loaded _

/-- The vote may launch an arm only on a continuing live request on both letters. -/
def approve (e : Edit s) (side : Bool) :=
  decide (continuing i e) && (i.center.2.req side).on && (requestsStep i side).on

/-- §14.12. The new cell lies strictly farther out than its neighbor on side j, which is a germ of its color
at the next address toward the center. A seed is at the center and has no such side. -/
def heir (e : Edit s) (j : Bool) : Prop :=
  e.kind = .germ ∧ i.adjacent j = true ∧ (i.side j).2.kind = .germ ∧ e.core.val.color = (i.side j).2.core.val.color ∧
    (i.side j).2.core.val.addr.val = e.core.val.addr.val + sign j ∧ outward e.core.val (!j)

scoped instance test_heir (e : Edit s) (j : Bool) : Decidable (heir i e j) := by
  unfold heir outward
  infer_instance

/-- A germ made by a run takes the end record of its maker on the maker's side. On the other side it records itself. -/
def birthEnds (e : Edit s) (j : Bool) := if heir i e j then (i.side j).2.ends j else e.core.val.addr

theorem birthEnds_own (e : Edit s) (j : Bool) (no : ¬heir i e j) : birthEnds i e j = e.core.val.addr := ite_eq_right no

def assembled (e : Edit s) : D s :=
  { core := writeCore i e.core
    tick := !i.center.2.tick
    depth := depthStep i
    -- §14.2 allows no Watch on an old vacancy.
    dying := if i.center.2.kind = .vac then fun _ => false else watchStep i
    death := e.death
    wish := wishStep i
    req := requestsStep i
    healing := e.healing
    decaying := if continuing i e then (controlStep i).2.1 else false
    markWait := if continuing i e then (controlStep i).2.2.1 else loaded _
    release := if continuing i e then (controlStep i).2.2.2 else loaded _
    slowWait := if continuing i e then slowStep i else loaded _
    passive := e.passive
    growWait := if e.kind = .latent ∨ i.center.2.kind.live then growTick i
      else fun _ _ => loaded _
    marchWait := if continuing i e then
      if ending i then loaded _ else marchClock i
      else startMarch e.kind
    thawWait := if i.center.2.kind = .member then (freezeStep i).keep else loaded _
    -- Outside a member body the same register holds the two color marks of a germ. A birth starts without marks.
    syncWait := if i.center.2.kind = .member ∧ e.kind = .member then syncClock i
      else if i.center.2.kind ≠ .vac ∧ (e.kind = .germ ∨ e.kind = .latent) then hueMarks i else 0
    raise := if i.center.2.kind = .member then (freezeStep i).rise
      else if e.kind = .germ then e.core.val.color else false
    residence := if e.kind = .member then addSeat i else i.center.2.nextResidence
    ends := if continuing i e then endsStep i else birthEnds i e
    dir := if continuing i e then dirStep i
      else if e.kind = .germ then decide (center s ≤ e.core.val.addr.val) else true
    doomDepth := fieldCount i doomTrack
    growDepth := Lantern.lane i
    approval := approve i e
    result := i.center.2.result }

def commit (e : Edit s) :=
  if e.kind = .vac then blankData s else assembled i e

def update := commit i (change i)

def step (s : Level) (v : Input (S s)) : D s := update (masked v)

/-- At the proof interface one may use the original masked neighborhood. -/
theorem step_eq : step s i = update (ports (alphabet s) i) := by
  rw [step,masked_eq]

/-- Field staging and vacancy normalization leave the selected kind unchanged. -/
theorem commit_kind (e : Edit s) : (commit i e).kind = e.kind := by
  unfold commit
  split
  · rename_i h; exact h.symm
  rfl

/-- The head switches exactly as the selected edit prescribes on an occupied output. -/
theorem commit_head (e : Edit s) (l : e.kind ≠ .vac) :
    (commit i e).repair.toHead = e.core.val.toHead := by
  rw [commit,ite_eq_right l]
  rfl

/-- A dormant or vacant old letter receives its exact activation,
including all the fields of the sibling test. -/
theorem commit_inactive (e : Edit s) (a : ¬i.center.2.kind.live) (l : e.kind ≠ .vac) :
    (commit i e).repair.toCell = e.core.val := by
  have m : i.center.2.kind ≠ .member := fun h => a (by simp [h,Kind.live])
  rw [commit,ite_eq_right l]
  change (writeCore i e.core).val = _
  simp [writeCore,m,a]

/-- The response clocks remain those of the chosen occupied action. -/
theorem commit_station (e : Edit s) (l : e.kind ≠ .vac) :
    (commit i e).station = e.station := by
  rw [commit,ite_eq_right l]
  rfl

end
end Gacs.Paper.Control
