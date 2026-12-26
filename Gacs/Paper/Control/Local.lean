module

public import Gacs.Paper.Control.Guards
public import Gacs.Paper.S17.Pause

/-! The control part used by Gap15.Protocol, S17.WritesFace and the physically paid switches. All tests are decidable, including the directed freeze and both signs of Heal-sync. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level} (i : Input (S s))

def read : Input (Repair s) :=
  ⟨i.center.2.repair,fun j => (i.side j).2.repair,i.adjacent⟩

def front := repairActors (read i)
def cells := repairCells (read i)

def sprouts : Input (Sprout s) :=
  ⟨i.center.2.sprout,fun j => (i.side j).2.sprout,i.adjacent⟩

def requests : Input (Actor s) :=
  ⟨raw i.center,fun j => raw (i.side j),i.adjacent⟩

def pulseRead : Input (Marked s) :=
  ⟨⟨(cells i).center,i.center.2.raise⟩,fun j =>
    ⟨(cells i).side j,(i.side j).2.raise⟩,i.adjacent⟩

def pinWrite (u : Input (Marked s)) (p : Counter coolTime) :=
  if blindPulse u false then freshPulse false (ask u false)
  else if blindPulse u true then freshPulse true (ask u true)
  else if discrepancy (rows u) false then freshPulse false (ask u false)
  else if discrepancy (rows u) true then freshPulse true (ask u true)
  else if l : leftNearer (rows u) then sendPulse (frost (u.side false) (loaded coolTime)) false l.1.2.1
  else if r : receives (rows u) true then sendPulse (frost (u.side true) (loaded coolTime)) true r.2.1
  else clearPulse (frost u.center p)

/-- Both directed propagation branches and the thaw clock execute the tested freeze rule. -/
theorem pinWrite_eq (u : Input (Marked s)) (p : Counter coolTime) :
    pinWrite u p = exposedPulse u p := by
  unfold pinWrite exposedPulse emit
  split_ifs <;> rfl

/-- Pitches from this address to its own end of the colony, the end included. -/
def roomAt (s : Level) (x : ℤ) (j : Bool) : ℤ := if j then (s.Q:ℤ)-x else x+1

/-- In the low half of its March countdown a member must have full support on this side,
counted up to the healing span or to its own end. -/
def lacks (j : Bool) :=
  i.center.2.marchWait.val ≤ pause ∧ (i.center.2.depth j).val < healSpan ∧
    ((i.center.2.depth j).val:ℤ) < roomAt s i.center.2.core.val.addr.val j

scoped instance test_lacks (j : Bool) : Decidable (lacks i j) := by
  unfold lacks; infer_instance

def lackSide : Option Bool :=
  if lacks i false then some false else if lacks i true then some true else none

theorem lackSide_some {j : Bool} (h : lackSide i = some j) : lacks i j := by
  unfold lackSide at h
  split_ifs at h with a b <;> cases h <;> assumption

theorem lackSide_none (h : ∀ j, ¬lacks i j) : lackSide i = none := by
  rw [lackSide,ite_eq_right (h _),ite_eq_right (h _)]

def freezeStep := propped (lackSide i) (pinWrite (pulseRead i) i.center.2.thawWait)

theorem send_ne {z : Frost} {j : Bool} (h : running z.pin) (p : points z.pin j) :
    (sendPulse z j h).pin.val ≠ 0 := by
  change z.pin.val + sign j ≠ 0
  cases j <;> simp [points,sign] at p ⊢ <;> omega

/-- Support matters only on the clearing branch: every other branch writes a nonzero mark. -/
theorem freeze_split : freezeStep i =
    if blindPulse (pulseRead i) false then freshPulse false (ask (pulseRead i) false)
    else if blindPulse (pulseRead i) true then freshPulse true (ask (pulseRead i) true)
    else if discrepancy (rows (pulseRead i)) false then freshPulse false (ask (pulseRead i) false)
    else if discrepancy (rows (pulseRead i)) true then freshPulse true (ask (pulseRead i) true)
    else if l : leftNearer (rows (pulseRead i)) then
      sendPulse (frost ((pulseRead i).side false) (loaded coolTime)) false l.1.2.1
    else if r : receives (rows (pulseRead i)) true then
      sendPulse (frost ((pulseRead i).side true) (loaded coolTime)) true r.2.1
    else propped (lackSide i) (clearPulse (frost (pulseRead i).center i.center.2.thawWait)) := by
  have new (j k : Bool) : (freshPulse j k).pin.val ≠ 0 := by
    cases j <;> simp [freshPulse,mark,sign]
  unfold freezeStep pinWrite
  split_ifs with a b c d e f
  · exact propped_ne _ (new _ _)
  · exact propped_ne _ (new _ _)
  · exact propped_ne _ (new _ _)
  · exact propped_ne _ (new _ _)
  · exact propped_ne _ (send_ne _ e.1.2.2)
  · exact propped_ne _ (send_ne _ f.2.2)
  rfl

def marchStep (u : Input (Cell s)) (w : Counter p₁) : Cell s × Counter p₁ :=
  let next := waitStep true w
  (if next.1 ∧ mayMarch u then plus u.center else u.center,
   if 0 < w.val ∧ w.val ≤ pause ∧ ¬mayMarch u then halfway else next.2)

/-- The first projection is the original March. The second uses the repaired pending delay. -/
theorem marchStep_eq (u : Input (Cell s)) (w : Counter p₁) :
    marchStep u w = shoulderMarch u w := by
  unfold marchStep shoulderMarch resumed march
  dsimp only
  split_ifs <;> rfl

def movement := marchStep (cells i) i.center.2.marchWait

/- A brief pin sent by a false contact can push an old disagreement
outside the repaired seam. Charge only continuous permission under
14.23 on the original freeze relay, including the farthest rear. -/
namespace Gate

def limit : ℕ := 128
abbrev Timer := Fin (limit+1)
variable {s : Level} (i : Input (Control.S s)) (w : Input Timer) (j : Bool)

/-- At the actual clock discrepancy require two ordinary members,
neither marked to decay or dying, with long support behind both. -/
def witness :=
  i.adjacent j ∧ discrepancy (cells i) j ∧
  Matched (cells i).center ((cells i).side j) j ∧
  i.center.2.decaying = false ∧ (i.side j).2.decaying = false ∧
  i.center.2.death.dying = false ∧ (i.side j).2.death.dying = false ∧
  delta < (i.center.2.depth (!j)).val ∧ delta < ((i.side j).2.depth j).val

instance test_witness : Decidable (witness i j) := by
  unfold witness
  infer_instance

/-- A charged read must agree with the current point of emission
or receive the same sign from the immediate preceding point. -/
def bears :=
  let x := (cells i).center
  let y := (cells i).side j
  points x.frozen j ∧
  ((Fourteen.height x.frozen = 1 ∧ i.center.2.raise = ask (pulseRead i) j ∧ witness i j) ∨
   (receives (cells i) j ∧ Fourteen.height x.frozen = Fourteen.height y.frozen + 1 ∧
     i.center.2.raise = (i.side j).2.raise ∧ 0 < (w.side j).val))

instance test_bears : Decidable (bears i w j) := by
  unfold bears
  dsimp only
  infer_instance

/-- Keep time only on a signed, unchanged receive, not on a queued thaw. -/
def eligible :=
  i.center.2.kind = .member ∧ (cells i).center.frozen = (freezeStep i).pin ∧
  i.center.2.raise = (freezeStep i).rise ∧ ∃ v, bears i w v

instance test_eligible : Decidable (eligible i w) := by
  unfold eligible
  infer_instance

def charge (b : Bool) (q : Timer) : Timer :=
  if b then ⟨min limit (q.val+1),by omega⟩ else 0

def clock : Timer := charge (decide (eligible i w)) w.center

/-- On a proposed local correction pay the price at the actuator
and at its immediate rear, including the outermost rear. -/
def ready :=
  eligible i w ∧ w.center.val = limit ∧
    ∃ v, points (cells i).center.frozen v ∧ (w.side (!v)).val = limit

instance test_ready : Decidable (ready i w) := by
  unfold ready
  infer_instance

end Gate

def meter (x : D s) : Gate.Timer :=
  if x.kind = .member then x.syncWait else 0

def slots : Input Gate.Timer :=
  ⟨meter i.center.2,fun v => meter (i.side v).2,i.adjacent⟩

def syncClock := Gate.clock i (slots i)

def permitted := Gate.ready i (slots i)
scoped instance test_permitted : Decidable (permitted i) := by
  unfold permitted
  infer_instance

def rephase :=
  if Seventeen.moves (pulseRead i) i.center.2.depth then
    if permitted i then adjust (cells i).center.age (sign i.center.2.raise)
    else (cells i).center.age
  else (cells i).center.age

/-- On a paid active member adjustment the signed correction
reads both old links, without any further clock charge. -/
theorem rephase_eq (go : permitted i) :
    rephase i = Seventeen.correct (pulseRead i) i.center.2.depth := by
  unfold rephase Seventeen.correct
  rw [ite_eq_left go]
  split_ifs <;> rfl

def service (u : Input (Repair s)) (delay : Counter Gap15.markDelay)
    (w : Counter releaseDelay) : Reach × Bool × Counter Gap15.markDelay × Counter releaseDelay :=
  let fire := waitStep (decide (¬anyExposed u ∧ ¬Fourteen.higher u)) w
  let spend := waitStep (decide (Gap15.slowMark u delay)) delay
  (if fire.1 then 0 else u.center.healing,
    if Gap15.slowMark u delay then u.center.decaying || (spend.1 || decide (Gap15.exhausted u.center))
    else decide (Fourteen.higher u), spend.2, fire.2)

/-- The concrete Control step uses the delayed clearing of a positive Healing count. -/
theorem service_eq (u : Input (Repair s)) (delay : Counter Gap15.markDelay)
    (w : Counter releaseDelay) : service u delay w = Gap15.clearStep u delay w := by
  unfold service Gap15.clearStep Gap15.repairControl
  dsimp only
  by_cases x : Gap15.slowMark u delay
  · by_cases a : anyExposed u <;> by_cases h : Fourteen.higher u <;>
      by_cases b : Gap15.exhausted u.center <;> simp [x,a,h,b]
  by_cases y : Fourteen.higher u <;> simp [x,y]

def controlStep := service (read i) i.center.2.markWait i.center.2.release

/-- The last call of an announced death countdown: the next call either kills the
cell or reloads its timer. -/
def lastCount {s : Level} (z : D s) : Prop := z.death.dying = true ∧ z.death.wait.val = 1

instance test_lastCount {s : Level} (z : D s) : Decidable (lastCount z) := by
  unfold lastCount
  infer_instance

/-- Exactly one call of the countdown is left. -/
theorem lastCount_left {s : Level} {z : D s} (h : lastCount z) : Fourteen.left z.death = 1 := by
  unfold Fourteen.left
  rw [ite_eq_left h.1,ite_eq_right (by rw [h.2]; decide),h.2]

/-- A cell with no death announcement is not on its last call. -/
theorem awake_spare {s : Level} {z : D s} (h : z.death.dying = false) : ¬lastCount z :=
  fun k => by have d := k.1; rw [h] at d; exact Bool.false_ne_true d

/-- An observed rear which is not on the last call of its countdown. -/
def lends (j : Bool) : Prop := observesRear (read i) j ∧ ¬lastCount (i.side j).2

/-- The earlier sufficient condition: an observed rear which is not dying. -/
theorem lends_of_lendsDepth {j : Bool} (h : lendsDepth (read i) j) : lends i j :=
  ⟨h.1,awake_spare h.2⟩

/-- The smaller of two depths. -/
def keep (a b : Depth) : Depth :=
  ⟨min a.val b.val,by
    have x := a.property
    have y := b.property
    rw [Set.mem_Icc] at x y ⊢
    omega⟩

/-- Watch-depth copies the rear's count. On the single call where the rear shows its
last countdown step the copy may only lower the stored value, never raise it. -/
def depthStep (j : Bool) : Depth :=
  if observesRear (read i) j then
    if lastCount (i.side j).2 then
      keep (i.center.2.depth j) (count (((read i).side j).depth j).val.succ)
    else count (((read i).side j).depth j).val.succ
  else count 1

/-- A rear not on its last call is copied exactly. -/
theorem depthStep_lends {j : Bool} (h : lends i j) :
    depthStep i j = count (((read i).side j).depth j).val.succ := by
  unfold depthStep
  rw [ite_eq_left h.1,ite_eq_right h.2]

/-- The stored depth never exceeds the plain copy through an observed rear. -/
theorem depthStep_le (j : Bool) :
    (depthStep i j).val ≤
      (Thirteen.watch (observesRear (read i) j) (((read i).side j).depth j)).val := by
  unfold depthStep Thirteen.watch
  by_cases r : observesRear (read i) j
  · rw [ite_eq_left r,ite_eq_left r]
    by_cases e : lastCount (i.side j).2
    · rw [ite_eq_left e]
      exact min_le_right _ _
    rw [ite_eq_right e]
  rw [ite_eq_right r,ite_eq_right r]

/-- Through an observed rear the new depth is at least the smaller of the old depth
and the copy. -/
theorem depthStep_keep {j : Bool} (r : observesRear (read i) j) :
    min (i.center.2.depth j).val (count (((read i).side j).depth j).val.succ).val ≤
      (depthStep i j).val := by
  unfold depthStep
  rw [ite_eq_left r]
  by_cases e : lastCount (i.side j).2
  · rw [ite_eq_left e]
    exact le_rfl
  rw [ite_eq_right e]
  exact min_le_right _ _

/-- Support of at least `n` pitches on this side, or up to the cell's own end. -/
def holds {s : Level} (n : ℕ) (z : D s) (j : Bool) : Prop :=
  min (min (n:ℤ) healSpan) (roomAt s z.core.val.addr.val j) ≤ ((z.depth j).val:ℤ)

theorem holds_one {z : D s} {j : Bool} {n : ℕ} (small : n ≤ 1) : holds n z j := by
  have := (z.depth j).property.1
  unfold holds
  omega

/-- Support counted for longer covers every shorter count. -/
theorem holds.mono {s : Level} {n m : ℕ} {z : D s} {j : Bool} (h : holds m z j) (le : n ≤ m) :
    holds n z j := by
  unfold holds at *
  omega

/-- With full support the member is not short on that side. -/
theorem holds.enough {j : Bool} {n : ℕ} (h : holds n i.center.2 j) (full : healSpan ≤ n) :
    ¬lacks i j := by
  rintro ⟨_,a,b⟩
  unfold holds at h
  omega

/-- One read raises the supported distance by one. -/
theorem depth_grows {j : Bool} {n : ℕ} (here : i.center.2.kind = .member)
    (near : endCell j (cells i).center.toHead ∨
      (paired (cells i) j ∧ (i.side j).2.kind = .member ∧ (i.side j).2.death.dying = false ∧ holds n (i.side j).2 j)) :
    min (min ((n+1:ℕ):ℤ) healSpan) (roomAt s i.center.2.core.val.addr.val j) ≤
      ((depthStep i j).val:ℤ) := by
  have legal : ∀ z : D s, z.kind = .member → 0 ≤ z.core.val.addr.val ∧ z.core.val.addr.val < s.Q :=
    fun z m => by
      have law : Twelve.legal z.core.val.toHead := z.core.property
      have k : z.core.val.kind = .member := m
      simpa only [Twelve.legal,k,innerAddr] using law
  have low := (depthStep i j).property.1
  have a := legal _ here
  by_cases e : endCell j (cells i).center.toHead
  · have pos : i.center.2.core.val.addr.val = endAddr s j :=
      (Int.emod_eq_of_lt a.1 a.2).symm.trans e
    rw [roomAt,pos]
    cases j <;> simp [endAddr] <;> omega
  obtain ⟨link,other,awake,deep⟩ := near.resolve_left e
  have b := legal _ other
  have rear : lends i j := ⟨⟨link,e⟩,awake_spare awake⟩
  have eq : (depthStep i j).val = min healSpan (max 1 (((i.side j).2.depth j).val+1)) := by
    rw [depthStep_lends i rear]
    rfl
  have addr : (i.side j).2.core.val.addr.val = i.center.2.core.val.addr.val + sign j := by
    rcases link.2.2.2.1 with w|w
    · exact w.2.1
    have q := w.1
    change (i.side j).2.core.val.addr.val % (s.Q:ℤ) = i.center.2.core.val.addr.val % (s.Q:ℤ) + sign j at q
    rwa [Int.emod_eq_of_lt b.1 b.2,Int.emod_eq_of_lt a.1 a.2] at q
  unfold holds at deep
  rw [addr] at deep
  rw [eq]
  unfold roomAt at deep ⊢
  cases j <;> simp [sign] at deep ⊢ <;> omega

def watchStep (j : Bool) :=
  if (i.side j).2.kind ≠ .vac then (i.side j).2.death.dying else i.center.2.dying j

def birthStep := if birth (requests i) then Kind.latent else i.center.2.kind

/-- Birth reads the raw delayed request. An effective bid for a live neighbor does not suffice. -/
theorem birthStep_eq : birthStep i = birthKind (requests i) := by
  unfold birthStep birthKind
  split_ifs <;> rfl

end
end Gacs.Paper.Control
