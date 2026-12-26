module

public import Gacs.Paper.S17.Duty

/-! 17.2 → Waiting. Isolate the exact turn windows in the original and the early-return argument. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q n : ℕ} {w : Purging A}
variable {o : ℤ} {rim : Rims s} {i : ℕ}
/-- Every physical row needed for the 21-site depth measurement
at a scheduled donor. No claim is made about any death flag or the
numeric depth or Healing value. -/
def rearRow (A : Scene s S D) (o : ℤ) (rim : Rims s) (i n : ℕ) (b : Time) :=
  let y := baseAt A o (rim.behind i n)
  let w := baseAt A o (rim.behind i (n+1))
  member A y b ∧ member A w b ∧ near A y (!rim.rightward) = w ∧
    Gap15.neighborsAt A y (!rim.rightward) b

/-- The rear of the last watched member: its own test, and its next physical row
unless it is the colony end. Watch-depth is lent through this member only while it is
supported from behind. -/
def rearLast (A : Scene s S D) (o : ℤ) (rim : Rims s) (i : ℕ) (b : Time) :=
  guard A.M A.h (baseAt A o (rim.behind i delta)) b true ∧
    ((rim.behind i delta:ℤ) ≠ endAddr s (!rim.rightward) → rearRow A o rim i delta b)

/-- Only the columns probed by Watch-depth, and only within their
individual turn. All observations are on the actual lower history. -/
def duringRim (A : Scene s S D) (o : ℤ) (rim : Rims s) (a : Time) :=
  ∀ i, i < rim.length → ∀ n, n < delta → ∀ u, rounds A a i ≤ u →
    u ≤ rounds A a (i+1) → guard A.M A.h (baseAt A o (rim.behind i n)) u true

/-- Shared input to the physical recovery checks. The interval need
not avoid Finish. Clock and ancestry evidence are used upstream to
obtain the rear links, not included as extra evidence for the grants. -/
structure DutyLine (f : Gap15.Fields A) (portal : Portal s A.M) (o : ℤ) (rim : Rims s)
    (a d : Time) where
  ground : Ground A
  act : Protocol f
  delay : ℕ
  clock : ClearClock f delay
  life : LifeRules A act.kill
  steady : Retained A o a d
  enough : rounds A a rim.length ≤ d
  actor : ∀ z, (portal.repair z).toActor = A.F z
  inspect : duringRim A o rim a
  unpaired : ∀ {i}, i < rim.length → workingAt A o rim a i → missingAt A o rim a i →
    ∀ {b}, rounds A a i ≤ b → b ≤ rounds A a (i+1) →
      ¬paired (repairCells (localView portal A.h (rim.point A o i) b)) rim.rightward
  behind : ∀ {i}, i < rim.length → workingAt A o rim a i → missingAt A o rim a i →
    ∀ {b}, rounds A a i ≤ b → b ≤ rounds A a (i+1) → ∀ {n}, n < delta →
    rearRow A o rim i n b
  last : ∀ {i}, i < rim.length → workingAt A o rim a i → missingAt A o rim a i →
    (∀ {b}, rounds A a i ≤ b → b ≤ rounds A a (i+1) → rearLast A o rim i b) ∨
    ∀ b, rounds A a i ≤ b → b ≤ rounds A a (i+1) →
      delta < ((portal.repair (A.h (rim.point A o i) b)).depth (!rim.rightward)).val

/-- The check on a constant forward face uses exactly the recipient's
two adjacent positions, even in the alternate arm argument. -/
def TurnDuty.line {portal : Portal s A.M} (k : TurnDuty f portal o rim a d t) :
    DutyLine f portal o rim a d where
  ground := k.checks.ground
  act := k.act
  delay := k.delay
  clock := k.clock
  life := k.life
  steady := k.steady
  enough := k.enough
  actor := k.actor
  inspect := fun _ m _ q₀ _ l e =>
    (k.checks.tests _ ⟨_,rim.enough m q₀.le,rfl⟩).check (Or.inl rfl)
      (le_self_add.trans l) (e.trans (((earlier A a m).trans k.enough).trans k.before))
  unpaired := fun {_} h live gap {_} l e => k.unpaired h live gap l e
  behind := fun {_} h live gap {_} l e {_} n => k.behind h live gap l e n
  last := fun {_} h live gap => .inl (fun {_} l e => k.last h live gap l e)

/-- The donor remains tested and occupied over the whole scheduled
interval, including the reserve following its observations. -/
theorem DutyLine.member_life {portal : Portal s A.M}
    (k : DutyLine f portal o rim a d) (turn : i < rim.length) (ready : workingAt A o rim a i) :
    MemberRun A (rim.point A o i) (rounds A a i) (rounds A a (i+1)) := by
  obtain ⟨b,ab,bt,m⟩ := ready
  have step := earlier A a (Nat.le_succ i)
  have paid := (earlier A a turn).trans k.enough
  refine ⟨k.ground,step,fun _ h => k.steady.stays _ (rim.on_grid turn) _ ab
    (bt.trans (step.trans paid)) m _ (bt.trans h.1) (h.2.trans paid),?_⟩
  intro v e
  have sight := k.inspect i turn 0 (by decide) v e.1 e.2
  rw [show rim.behind i 0 = rim.addr i by simp [Rims.behind]] at sight
  exact sight

end
end Gacs.Paper.Seventeen
