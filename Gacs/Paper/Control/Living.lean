module

public import Gacs.Paper.Control.Signals
public import Gacs.Paper.Control.Request
public import Gacs.Paper.Control.Fields

/-! Sections 15.12 and 16 use the actual switch of a live cell. Read both ages before writing. Resolve competing requests against the old cell. Die precedes Finish and the clock. A successful active Member bid holds a weaker live recipient until Die has finished. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level}

abbrev covered (x : Cell s) (j : Bool) := protectedNow x j

scoped instance test_covered (x : Cell s) (j : Bool) : Decidable (covered x j) := by
  unfold covered
  infer_instance

def unsheltered (u : Input (Cell s)) (j : Bool) :=
  u.center.kind.live ∧ ¬paired u j ∧ ¬covered u.center j

scoped instance test_unsheltered (u : Input (Cell s)) (j : Bool) :
    Decidable (unsheltered u j) := by
  unfold unsheltered
  infer_instance

/-- The corrected dates and center protection never change a Member's own exposure. -/
theorem member_edge (u : Input (Cell s)) (j : Bool) (m : u.center.kind = .member) :
    unsheltered u j ↔ exposed u j := by
  simp [unsheltered,exposed,covered,protectedNow,legitimate,m,Kind.extension]

variable (i : Input (S s))

def atCut := cut s (cells i).center.age.val

scoped instance test_atCut : Decidable (atCut i) := by
  unfold atCut
  infer_instance

/-- The cell outside an arm cell, if it is a cell of the same arm, has reached the last age. -/
def armCut := ∀ D, i.center.2.kind = .growth D → i.adjacent D = true →
  (i.side D).2.kind = .growth D →
  ((cells i).side D).addr.val = (cells i).center.addr.val + sign D →
  ((cells i).side D).age.val = s.U-1

scoped instance test_armCut : Decidable (armCut i) := by
  unfold armCut
  infer_instance

/-- A growth cell this young never pays its timer back. -/
def early := (∃ k, i.center.2.kind = .growth k) ∧ i.center.2.core.val.age.val ≤ Gap15.growAt s
scoped instance test_early : Decidable (early i) := by unfold early; infer_instance

/-- An arm cell at the last age does not finish before the cell outside it is there. A young one waits too. -/
def armWait := (atCut i ∧ ¬armCut i) ∨ early i

scoped instance test_armWait : Decidable (armWait i) := by
  unfold armWait
  infer_instance

theorem armWait_arm (w : armWait i) : ∃ D, i.center.2.kind = .growth D := by
  rcases w with w|w
  · by_contra! no
    exact w.2 fun D g => (no D g).elim
  · exact w.1

theorem not_armWait (k : ∀ D, i.center.2.kind ≠ .growth D) : ¬armWait i :=
  fun w => (armWait_arm i w).elim fun D g => k D g

def contact := atCut i ∨ Fourteen.left i.center.2.death < 264
scoped instance test_contact : Decidable (contact i) := by unfold contact; infer_instance

def pressure := i.center.2.kind ≠ .member ∧ ((∃ j, Seventeen.offer (read i) j) ∨ armWait i)

scoped instance test_pressure : Decidable (pressure i) := by
  unfold pressure
  infer_instance

def marksKill :=
  i.center.2.decaying = true ∧ ∃ j, unsheltered (cells i) j

scoped instance test_marksKill : Decidable (marksKill i) := by
  unfold marksKill
  infer_instance

def alignedGerm (j : Bool) :=
  i.adjacent j ∧ (i.side j).2.kind = .germ ∧
  ((cells i).side j).addr.val = (cells i).center.addr.val + sign j

scoped instance test_alignedGerm (j : Bool) : Decidable (alignedGerm i j) := by
  unfold alignedGerm
  infer_instance

/-- CORRECTED. A growing germ cell whose record says that its arm goes on beyond it, with no cell of the arm there.
The proof of Lemma 21.9 uses that a cut germ decays wholly within its computation part. With the edge rule of
§13.3 alone the stump would stand, because the outer edge of every germ cell is protected. This edge is not. -/
def severed (j : Bool) :=
  i.center.2.kind = .germ ∧ (cells i).center.age.val < Gap15.stopAt s ∧
    i.center.2.ends j ≠ (cells i).center.addr ∧ ¬alignedGerm i j

scoped instance test_severed (j : Bool) : Decidable (severed i j) := by
  unfold severed
  infer_instance

def purgeHere :=
  ∃ j, ¬supportsAt (cells i) j ∧ (¬covered (cells i).center j ∨ severed i j) ∧
    ((i.center.2.depth (!j)).val ≤ delta ∨ i.center.2.kind ≠ .member ∨
      ((cells i).center.doomed = true ∧ s.U-2*s.Q < (cells i).center.age.val))

scoped instance test_purgeHere : Decidable (purgeHere i) := by
  unfold purgeHere
  infer_instance

def channel (k : Kind) := ∃ j, k = .channel j

scoped instance test_channel (k : Kind) : Decidable (channel k) := by
  unfold channel
  infer_instance

def charged := pressure i ∨ rival i ∨ purgeHere i ∨ marksKill i ∨ extPressure i ∨
  (channel i.center.2.kind ∧ contact i) ∨ i.center.2.expired

scoped instance test_charged : Decidable (charged i) := by
  unfold charged
  infer_instance

def timerOut := if charged i then Fourteen.next i.center.2.death else some (fresh p₁)

def terminal := (cells i).center.doomed = true ∨
    (i.center.2.kind = .germ ∧ ¬innerAddr s (cells i).center.addr.val)

scoped instance test_terminal : Decidable (terminal i) := by
  unfold terminal
  infer_instance

/-- The 13.3 nonbreaking test as applied at the 19.12
age change on continued members. A nearer neighbor has
already crossed, or the farther one is at the final age. -/
def acceptsCut (x y : Cell s) :=
  (Thirteen.ahead y x ∧ y.age.val = 0) ∨
  (Thirteen.ahead x y ∧ y.age.val = s.U-1)

scoped instance test_acceptsCut (x y : Cell s) : Decidable (acceptsCut x y) := by
  unfold acceptsCut
  infer_instance

def safeCut :=
  i.center.2.kind = .member → (cells i).center.doomed = false →
    ∀ j, i.adjacent j → ((cells i).side j).kind = .member →
      siblings (cells i).center ((cells i).side j) j →
      acceptsCut (cells i).center ((cells i).side j)

scoped instance test_safeCut : Decidable (safeCut i) := by
  unfold safeCut
  infer_instance

def paidCut :=
  atCut i ∧ i.center.2.kind = .member ∧ (cells i).center.doomed = false ∧
    (cells i).center.frozen.val = 0 ∧ safeCut i

scoped instance test_paidCut : Decidable (paidCut i) := by
  unfold paidCut
  infer_instance

/- The original March counter also pays for the transition
from the final age to age zero on a continuing member. An
unsafe or marked input leaves the inhibited count in force. -/
/-- Preserve the final sibling link during successful germ Finish.
   At U−2 the last two remaining March calls are released in order.
   A pitch reaches 2 after its outward neighbors and reaches 1
   after its inward neighbor finishes. No separate state is added. -/
def preparatory :=
  i.center.2.kind = .germ ∧ (cells i).center.age.val = s.U-2

def beforeWave :=
  ∀ j, alignedGerm i j → Thirteen.ahead (cells i).center ((cells i).side j) →
    ((cells i).side j).age.val = s.U-2 ∧ (i.side j).2.marchWait.val = 2

def afterWave :=
  ∀ j, alignedGerm i j → Thirteen.ahead ((cells i).side j) (cells i).center →
    False

def onHold :=
  (i.center.2.marchWait.val = 3 ∧ ¬beforeWave i) ∨
  (i.center.2.marchWait.val = 2 ∧ ¬afterWave i)

scoped instance test_preparatory : Decidable (preparatory i) := by
  unfold preparatory
  infer_instance

scoped instance test_onHold : Decidable (onHold i) := by
  unfold onHold beforeWave afterWave
  infer_instance

/-- **The cells of an arm agree at U−2.** As for the germ, the last two March calls are released in order: a cell reaches 2 after
the cell outside it, and 1 after the cell inside it has reached the last age. A cell whose age does not fit holds nobody. The counter runs down to 1 without a look at the
siblings, and the step itself is the ordinary one. -/
def armTurn :=
  (∃ D, i.center.2.kind = .growth D) ∧ (cells i).center.age.val = s.U-2 ∧ 1 < i.center.2.marchWait.val

def armReady := ∀ D, i.center.2.kind = .growth D → i.adjacent D = true →
  (i.side D).2.kind = .growth D →
  ((cells i).side D).addr.val = (cells i).center.addr.val + sign D →
  (((cells i).side D).age.val = s.U-1 ∨
    (((cells i).side D).age.val = s.U-2 ∧ (i.side D).2.marchWait.val = 2)) ∨
    ((cells i).side D).age.val+3 < s.U

def armFollow := ∀ D, i.center.2.kind = .growth D → i.adjacent (!D) = true →
  (i.side (!D)).2.kind = .growth D →
  ((cells i).side (!D)).addr.val = (cells i).center.addr.val + sign (!D) →
  ¬((cells i).side (!D)).age.val = s.U-2

def armHold :=
  (i.center.2.marchWait.val = 3 ∧ ¬armReady i) ∨
  (i.center.2.marchWait.val = 2 ∧ ¬armFollow i)

scoped instance test_armTurn : Decidable (armTurn i) := by
  unfold armTurn
  infer_instance

scoped instance test_armReady : Decidable (armReady i) := by
  unfold armReady
  infer_instance

scoped instance test_armFollow : Decidable (armFollow i) := by
  unfold armFollow
  infer_instance

scoped instance test_armHold : Decidable (armHold i) := by
  unfold armHold
  infer_instance

def marchClock :=
  if paidCut i then (waitStep true i.center.2.marchWait).2
  else if preparatory i then
    if onHold i then i.center.2.marchWait else (waitStep true i.center.2.marchWait).2
  else if armTurn i then
    if armHold i then i.center.2.marchWait else (waitStep true i.center.2.marchWait).2
  else (movement i).2

theorem march_regular (off : ¬preparatory i) (calm : ¬armTurn i) :
    marchClock i = if paidCut i then (waitStep true i.center.2.marchWait).2 else (movement i).2 := by
  rw [marchClock,ite_eq_right off,ite_eq_right calm]

theorem march_other (other : i.center.2.kind ≠ .germ) (calm : ¬armTurn i) :
    marchClock i = if paidCut i then (waitStep true i.center.2.marchWait).2 else (movement i).2 :=
  march_regular i (fun q => other q.1) calm

theorem purge_member (m : i.center.2.kind = .member) {j : Bool}
    (h : ¬covered (cells i).center j ∨ severed i j) : ¬covered (cells i).center j :=
  h.resolve_right fun q => Kind.noConfusion (m.symm.trans q.1)

theorem member_turn (m : i.center.2.kind = .member) : ¬armTurn i :=
  fun q => q.1.elim fun _ g => Kind.noConfusion (m.symm.trans g)

theorem germ_turn (m : i.center.2.kind = .germ) : ¬armTurn i :=
  fun q => q.1.elim fun _ g => Kind.noConfusion (m.symm.trans g)

theorem march_member (m : i.center.2.kind = .member) :
    marchClock i = if paidCut i then (waitStep true i.center.2.marchWait).2 else (movement i).2 :=
  march_other i (by rw [m];decide) (member_turn i m)

theorem before_turn {u : ℕ} (young : u < Gap15.growAt s) : u < s.U-2 := by
  have prior : Gap15.growAt s ≤ Gap15.stopAt s := Nat.sub_le _ _
  have limit := Gap15.stop_le s
  have latest := (stages s).2.2.2.2.2
  omega

theorem march_early (young : i.center.2.core.val.age.val < s.U-2) :
    marchClock i = if paidCut i then (waitStep true i.center.2.marchWait).2 else (movement i).2 :=
  march_regular i (fun q => young.ne q.2) (fun q => young.ne q.2.1)

theorem march_high (large : Seventeen.pause < i.center.2.marchWait.val) :
    marchClock i = if paidCut i then (waitStep true i.center.2.marchWait).2 else (movement i).2 := by
  have high : 65 < i.center.2.marchWait.val := large
  have active : ¬onHold i := by unfold onHold;omega
  have loose : ¬armHold i := by unfold armHold;omega
  rw [marchClock,ite_eq_right active,ite_eq_right loose]
  have rolled : (movement i).2 = (waitStep true i.center.2.marchWait).2 := by
    change (if 0 < i.center.2.marchWait.val ∧ i.center.2.marchWait.val ≤ pause ∧
        ¬mayMarch (cells i) then halfway else _) = _
    exact ite_eq_right (fun g => large.not_ge g.2.1)
  rw [rolled,ite_self,ite_self]

theorem march_fires (one : i.center.2.marchWait.val = 1) (allowed : mayMarch (cells i)) :
    marchClock i = loaded p₁ := by
  have active : ¬onHold i := by unfold onHold;omega
  have loose : ¬armTurn i := by unfold armTurn;omega
  simp only [marchClock,ite_eq_right active,ite_eq_right loose,movement,marchStep,allowed,not_true_eq_false,
    and_false,ite_false,waitStep,one]
  split_ifs <;> rfl

theorem march_spent : i.center.2.marchWait.val ≤ (marchClock i).val+1 := by
  have rolled : i.center.2.marchWait.val ≤ (waitStep true i.center.2.marchWait).2.val+1 := by
    have h := i.center.2.marchWait.isLt
    simp only [waitStep,Bool.not_true,Bool.false_or,decide_eq_true_eq,loaded]
    split_ifs <;> simp only <;> omega
  rw [marchClock]
  split_ifs
  · exact rolled
  · exact Nat.le_succ _
  · exact rolled
  · exact Nat.le_succ _
  · exact rolled
  rw [movement,marchStep_eq]
  exact Seventeen.next_pause _ _

/-- The exit sites of a row: the center and, in a row of at least 1000 pitches, the pitch 400 to its right.
They are so far apart that a strip of less than 400 pitches contains at most one of them. -/
def midway (s : Level) (a : ℤ) :=
  a = center s ∨ (1000 ≤ s.Q ∧ a = center s+400)

scoped instance test_midway (s : Level) (a : ℤ) : Decidable (midway s a) := by
  unfold midway
  infer_instance

/-- On an exit site a marked member at its last age sees the next member toward the center
in the new period, and has a full run of marks behind it on the other side. It leaves at once.
Without this exit a strike that clears the mark of the center alone would release the whole row. -/
def expelled :=
  i.center.2.kind = .member ∧ (cells i).center.doomed = true ∧
    midway s (cells i).center.addr.val ∧
    ∃ j, (i.adjacent j = true ∧ Matched (cells i).center ((cells i).side j) j ∧
      ((cells i).side j).age.val = 0) ∧ Thirteen.ahead ((cells i).side j) (cells i).center ∧
      (i.center.2.doomDepth (!j)).val = healSpan

scoped instance test_expelled : Decidable (expelled i) := by
  unfold expelled
  infer_instance

def ending :=
  atCut i ∧ ¬pressure i ∧ ¬channel i.center.2.kind ∧
    ((cells i).center.frozen.val = 0 ∨ expelled i) ∧ safeCut i ∧
    (i.center.2.kind = .member → (cells i).center.doomed = false →
      i.center.2.marchWait.val = 1) ∧
    (i.center.2.kind = .member → (cells i).center.doomed = true →
      (cells i).center.addr.val = center s ∨ expelled i)

theorem midway_center (s : Level) : midway s (center s) := .inl rfl

variable {i} in
/-- A marked member ends its period on an exit site only. -/
theorem ending.near (e : ending i) (mem : i.center.2.kind = .member) (mark : (cells i).center.doomed = true) :
    midway s (cells i).center.addr.val := by
  rcases e.2.2.2.2.2.2 mem mark with h|h
  · rw [h]; exact midway_center s
  exact h.2.2.1

variable {i} in
theorem ending.still (e : ending i) (clean : (cells i).center.doomed = false) :
    (cells i).center.frozen.val = 0 :=
  e.2.2.2.1.resolve_right fun h => Bool.false_ne_true (clean.symm.trans h.2.1)

scoped instance test_ending : Decidable (ending i) := by
  unfold ending
  infer_instance

def decision := (cells i).center.age.val = s.process ∧ ¬atCut i ∧ i.center.2.kind = .member

scoped instance test_decision : Decidable (decision i) := by
  unfold decision
  infer_instance

namespace Lantern
def centerAt (s : Level) : Bool → Bool → ℕ
  | false, false => s.Q / 2 - 3600000000
  | false, true  => s.Q / 2 - 1200000000
  | true,  false => s.Q / 2 + 1200000000
  | true,  true  => s.Q / 2 + 3600000000

def numeral (v : Decision) :=
  1 + (!v.doomed && v.growing false).toNat +
      2 * (!v.doomed && v.growing true).toNat + 4 * v.color.toNat

variable (m n : Bool)
def fromLeft := fieldPort i false ∧
    (centerAt s m n : ℤ) < i.center.2.core.val.addr.val
def fromRight := fieldPort i true ∧
    i.center.2.core.val.addr.val < (centerAt s m n : ℤ)

instance dl : Decidable (fromLeft i m n) := by unfold fromLeft; infer_instance
instance dr : Decidable (fromRight i m n) := by unfold fromRight; infer_instance

def lane :=
  let own := i.center.2.growDepth m n
  if i.center.2.kind = .member then
    if decision i then count (numeral i.center.2.result)
    else if growPhase s (cells i).center.age.val then
      if fromLeft i m n then (i.side false).2.growDepth m n
      else if fromRight i m n then (i.side true).2.growDepth m n
      else own
    else own
  else count 1

end Lantern

def ageOut :=
  if i.center.2.kind = .member ∧ (cells i).center.frozen.val ≠ 0 then rephase i
  else (movement i).1.age

/-- CORRECTED. A germ cell off the center takes the bit only from the next cell of its own home, of its own age or one
more. Printed, it reads the bit of whatever stands on that side. Then a cell cut off from its center takes the bit of a
stranger, or of a center born anew in the old place, and goes on to win contests with a bit its home never tossed.

CORRECTED. The first stage has the bit 0, and the center tosses at the start of every later stage. Printed, it tosses at
birth too. Between two germs of one size with the bit 1 which face each other across one empty place, a cell is born, is
killed if its toss is 0, and is born again. The number of these tosses has no bound, so no fixed number of coins pays for
them, and an attempt at growth needs all tosses near by. -/
def dominantStep :=
  let x := i.center.2.sprout
  if x.kind ≠ .germ then
    if decision i then i.center.2.result.color
    else if i.center.2.kind = .member then keepTone i
    else x.dominant
  else if x.addr.val = center s then
    if x.age = x.stageStart ∧ i.center.2.marchWait.val = p₁-3 ∧ x.age.val ≠ 0 then i.center.1
    else x.dominant
  else
    let r := decide (x.addr.val < center s)
    if (i.adjacent r ∧ (i.side r).2.kind = .germ ∧ (i.side r).2.sprout.addr.val = x.addr.val + sign r) ∧
        layer (i.side r).2.sprout.toCell x.toCell then (i.side r).2.sprout.dominant
    else x.dominant

def liveCore : goodCell s :=
  let x := (cells i).center
  let st := stageUpdate x
  let d := i.center.2.result
  let y : Cell s := {x with
    age := ageOut i
    doomed := if decision i then d.doomed else headDoom i
    growing := if decision i then fun j => !d.doomed && d.growing j
      else if i.center.2.kind = .member then fun j => !(keepDoom i) && keepGrow i j
      else x.growing
    size := sizeStep i (ageOut i)
    stageStart := st.stageStart
    stageEnd := st.stageEnd
    dominant := dominantStep i }
  ⟨y,by
    have l := i.center.2.core.property
    change Twelve.legal x.toHead at l
    simp only [Twelve.legal] at l ⊢
    exact l⟩

/-- Algorithm 19.12 installs the new utility track. The physical Color
is unchanged, independently of the encoded decision at this site. -/
def finishCore : goodCell s :=
  let x := (cells i).center
  let y : Cell s := {x with
    kind := .member
    addr := asAddress x
    age := zeroAge s
    growing := fun _ => false }
  ⟨y,(located 0 x.toHead).1⟩

def killed : goodCell s :=
  ⟨{(cells i).center with kind := .latent},trivial⟩

structure Edit (s : Level) where
  core : goodCell s
  death : Timer p₁
  passive : Counter p₁
  healing : Reach

def Edit.kind (e : Edit s) := e.core.val.kind
def Edit.station (e : Edit s) : Station := ⟨e.kind,e.death,e.passive⟩

def retired (d : Timer p₁) : Edit s :=
  ⟨killed i,d,loaded _,0⟩

def proceed (d : Timer p₁) : Edit s :=
  ⟨liveCore i,d,i.center.2.passive,(controlStep i).1⟩

def finish (d : Timer p₁) : Edit s :=
  if terminal i then retired i ⟨true,d.wait⟩
  else ⟨finishCore i,d,i.center.2.passive,(controlStep i).1⟩

def living : Edit s :=
  match timerOut i with
  | none => retired i i.center.2.death
  | some t => if ending i then finish i t else proceed i t

end
end Gacs.Paper.Control
