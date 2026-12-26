module

public import Gacs.Paper.Control.Local

/-! §15.16 and §16.3 trace every successful incoming animation through the corresponding old outgoing wish. The germ windows on pp.137–138 use the upper ratio 3/2, multiplied through by ten in local units. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level} (i : Input (S s))

scoped instance test_reached (j : Bool) (x : Sprout s) : Decidable (reached j x) := by
  unfold Fourteen.reached
  infer_instance

scoped instance test_larger (x y : Sprout s) : Decidable (larger x y) := by
  unfold larger
  infer_instance

scoped instance test_dwarfed (x y : Sprout s) : Decidable (dwarfed x y) := by
  unfold dwarfed
  infer_instance

scoped instance test_settled (x : Sprout s) : Decidable (offCount x) := by
  unfold offCount
  infer_instance

scoped instance test_privilege (x y : Sprout s) (j : Bool) : Decidable (privileged j x y) := by
  unfold privileged
  infer_instance

scoped instance test_contest (x y : Sprout s) (j : Bool) : Decidable (gLess j x y) := by
  unfold gLess
  infer_instance

def shiftCost (x : Sprout s) := 75*(p₂+1)*(centerDist x.toCell).toNat

/-- CORRECTED in two points, the last line. Only the real end of the arm bids: a cell which still records cells beyond it
has lost them, and its germ is on the way out. And nobody bids in the first part of the growing time, so that
a germ which was cut before its count is gone before its count could be used against anybody. -/
def germWants (x : Sprout s) (j : Bool) :=
  x.kind = .germ ∧ gGrowing x.toCell ∧
    10*x.age.val + s.plan.R*x.size.val < 10*x.stageEnd.val + shiftCost x ∧
    x.age.val < Gap15.stopAt s ∧ germEnd s false < x.addr.val ∧
    x.addr.val < germEnd s true ∧ j = x.dir ∧ j = outwardAttempt x ∧
    centerDist x.toCell < x.size.val ∧
    x.ends j = x.addr ∧ 20*x.stageStart.val + 3*(s.plan.R*x.size.val) ≤ 20*x.age.val

scoped instance test_desire (x : Sprout s) (j : Bool) : Decidable (germWants x j) := by
  unfold germWants
  infer_instance

/-- CORRECTED: a target with at least two digits (base 4) less than the challenger is open in every phase.
Leave one physical τ₂ per donor pitch before the unshifted
end of its active request. Latent adaptation is unchanged. -/
def challengedHere (u : Input (Sprout s)) (j : Bool) :=
  u.center.kind = .germ ∧ (u.side j).wish (!j) = .germ ∧
  (u.side j).creating (!j) = true ∧ (u.side j).dying.self = false ∧
  (offCount u.center ∨ dwarfed u.center (u.side j)) ∧
  (10*u.center.age.val + shiftCost u.center < 10*u.center.stageEnd.val ∨ dwarfed u.center (u.side j)) ∧
  ((u.center.size.val < 5*s.Q ∧
    10*(u.side j).age.val + (s.plan.R+230)*(u.side j).size.val < 10*(u.side j).stageEnd.val) ∧
    (u.side j).addr.val ≠ u.center.addr.val + sign j) ∧
  gLess j u.center (u.side j) ∧ gLess j (u.side (!j)) (u.side j)

scoped instance test_challenge (u : Input (Sprout s)) (j : Bool) :
    Decidable (challengedHere u j) := by
  unfold challengedHere
  infer_instance

/-- §§14.16, 21.4. Only a germ of the same color takes a germ away. The issuer sends its own color with its wish, in `raise`,
which only a member uses otherwise. So the test needs no contact and holds across a gap. -/
def alike (j : Bool) : Prop := i.center.2.core.val.color = (i.side j).2.raise

scoped instance test_alike (j : Bool) : Decidable (alike i j) := by
  unfold alike
  infer_instance

/-- §§14.6, 21.12. A germ keeps one mark for each side while it stands and while it is marked to retire: the last germ
seen there had another color. Only these two states trust the stored marks. A fresh latent, a member or an arm does not. -/
def recalls : Prop := i.center.2.kind = .germ ∨ i.center.2.kind = .latent ∧ i.center.2.death.dying = true

scoped instance test_recalls : Decidable (recalls i) := by
  unfold recalls
  infer_instance

/-- The stored mark for side j. The two marks are the two low bits of `syncWait`, which only a member uses otherwise. -/
def hueHeld (d : D s) (j : Bool) : Prop := d.syncWait.val = 3 ∨ d.syncWait.val = if j then 2 else 1

scoped instance test_hueHeld (d : D s) (j : Bool) : Decidable (hueHeld d j) := by
  unfold hueHeld
  infer_instance

/-- The mark for side j after this read. A germ in sight sets it afresh. Without one the stored mark stays. -/
def hueMark (j : Bool) : Prop := (i.side j).2.kind = .germ ∧ ¬alike i j ∨
  (i.side j).2.kind ≠ .germ ∧ recalls i ∧ hueHeld i.center.2 j

scoped instance test_hueMark (j : Bool) : Decidable (hueMark i j) := by
  unfold hueMark
  infer_instance

/-- Both marks as they are stored. -/
def hueMarks : Counter 128 :=
  ⟨(if hueMark i false then 1 else 0)+(if hueMark i true then 2 else 0),by split_ifs <;> decide⟩

theorem held_marks (d : D s) (e : d.syncWait = hueMarks i) (j : Bool) : hueHeld d j ↔ hueMark i j := by
  unfold hueHeld
  rw [e]
  unfold hueMarks
  by_cases a : hueMark i false <;> by_cases b : hueMark i true <;> cases j <;> simp [a,b]

/-- A germ gives way only to a germ of its own color, and across a gap only if neither of its sides is marked. -/
def cedes (j : Bool) : Prop := alike i j ∧ (i.adjacent j = true ∨ ∀ r, ¬hueMark i r)

scoped instance test_cedes (j : Bool) : Decidable (cedes i j) := by
  unfold cedes
  infer_instance

/-- With a germ of its own color in sight on each side a cell carries no mark, whatever was stored. -/
theorem cedes_between (seen : ∀ r, (i.side r).2.kind = .germ ∧ alike i r) (j : Bool) : cedes i j :=
  ⟨(seen j).2,.inr fun r h => h.elim (fun h => h.2 (seen r).2) fun h => h.1 (seen r).1⟩

def rival := ∃ j, challengedHere (sprouts i) j ∧ cedes i j

scoped instance test_rival : Decidable (rival i) := by
  unfold rival
  infer_instance

def extending (j : Bool) :=
  (front i).center.kind ≠ .germ ∧ extension s (front i).center.age.val ∧
    canOffer (front i) j false

def growingTo (j : Bool) :=
  Gap15.growAt s < (front i).center.age.val ∧ (front i).center.age.val ≤ Gap15.stopAt s ∧
  (front i).center.growing j = true ∧ canOffer (front i) j true

scoped instance test_extending (j : Bool) : Decidable (extending i j) := by
  unfold extending
  infer_instance

scoped instance test_growingTo (j : Bool) : Decidable (growingTo i j) := by
  unfold growingTo
  infer_instance

/-- On a member output reuse residence for the paired inward run.
The counter on a new member is zero. A true-end bid requires 38. -/
def facing := decide (i.center.2.core.val.addr.val < center s)

def addSeat : Fin (100*s.U+1) :=
  if i.center.2.kind = .member ∧ (i.side (facing i)).2.kind = .member ∧ paired (cells i) (facing i)
  then ⟨min 38 (min (i.center.2.residence.val+1) (max 17 (i.side (facing i)).2.residence.val+1)), by
    have h := (stages s).1; unfold Level.U; omega⟩ else 0

def edgeCredit :=
  (i.center.2.core.val.addr.val ≤ 22 ∨ (s.Q:ℤ) ≤ i.center.2.core.val.addr.val+23) →
  38 ≤ i.center.2.residence.val


scoped instance test_credit : Decidable (edgeCredit i) := by
  unfold edgeCredit
  infer_instance

def announces (j : Bool) :=
  memberWish (read i) j ∧ delta < (i.center.2.depth (!j)).val ∧ edgeCredit i

scoped instance test_announces (j : Bool) : Decidable (announces i j) := by
  unfold announces
  infer_instance

def wishStep (j : Bool) : Kind :=
  if announces i j then .member
  else if germWants i.center.2.sprout j then .germ
  else if growingTo i j then .growth j
  else if extending i j then .channel j
  else .latent

/-- Weaker than an arm cell or an arm wish of direction k, for growth or for the channel.
An arm to the right is stronger than the same arm to the left. -/
def meek (g k : Bool) (c : Kind) : Prop := c.strength < (Fourteen.ext g k).strength

/-- The cell shows on side j that a claim of an arm on it is being timed. -/
def urged (g : Bool) (d : D s) (j : Bool) : Prop := d.growWait j g ≠ loaded _

/-- A fresh wish at least as strong as each arm claim on the neighbour which is in sight. -/
def bold₀ (j : Bool) : Prop := ∀ g, ¬meek g (!j) (wishStep i j) ∨ ¬urged g (i.side j).2 j

/-- A germ or a latent sees on side j nothing live but a germ of its own color. -/
def kin (j : Bool) : Prop := i.center.2.kind = .germ ∨ i.center.2.kind = .latent →
  (i.side j).2.kind.live → (i.side j).2.kind = .germ ∧ alike i j

/-- §21.4. Only such a call may keep a request toward a neighbour which is in sight. A germ beside an unlike germ, a member
or an arm keeps its lock, so its request starts from the call at which that neighbour is gone. -/
def bold (j : Bool) : Prop := bold₀ i j ∧ kin i j

scoped instance test_meek (g k : Bool) (c : Kind) : Decidable (meek g k c) := by
  unfold meek
  infer_instance

scoped instance test_urged (g : Bool) (d : D s) (j : Bool) : Decidable (urged g d j) := by
  unfold urged
  infer_instance

scoped instance test_bold₀ (j : Bool) : Decidable (bold₀ i j) := by
  unfold bold₀
  infer_instance

scoped instance test_kin (j : Bool) : Decidable (kin i j) := by
  unfold kin
  infer_instance

scoped instance test_bold (j : Bool) : Decidable (bold i j) := by
  unfold bold
  infer_instance

theorem member_bold (j : Bool) (w : wishStep i j = .member) : bold i j :=
  ⟨fun g => .inl (by rw [w]; cases j <;> cases g <;> decide),fun c => by
    have a : announces i j := by
      by_contra no
      rw [wishStep,ite_eq_right no] at w
      split_ifs at w
    have m : i.center.2.kind = .member := a.1.2.1
    rcases c with c|c <;> exact Kind.noConfusion (m.symm.trans c)⟩

/-- A germ or a latent writes no wish of a member or an arm. -/
theorem quiet_wish (h : i.center.2.kind = .germ ∨ i.center.2.kind = .latent) (r : Bool) :
    wishStep i r = .germ ∨ wishStep i r = .latent := by
  have no : ¬announces i r := by
    intro d
    have e : i.center.2.kind = .member := d.1.2.1
    rcases h with e'|e' <;> rw [e] at e' <;> contradiction
  have deny (g : Bool) : ¬canOffer (front i) r g := by
    intro d
    have e : i.center.2.kind.extension r ∨ i.center.2.kind = .member := d.2.1.imp And.left And.right
    rcases h with e'|e' <;> simp [e',Kind.extension] at e
  rw [wishStep,ite_eq_right no,ite_eq_right (show ¬growingTo i r from fun e => deny true e.2.2.2),
    ite_eq_right (show ¬extending i r from fun e => deny false e.2.2)]
  split <;> simp

theorem kin_of (j : Bool) (w : wishStep i j ≠ .germ ∧ wishStep i j ≠ .latent) : kin i j :=
  fun c => ((quiet_wish i c j).elim w.1 w.2).elim

def requestsStep (j : Bool) :=
  if i.center.2.kind = .vac then unloaded
  else guardedStep (i.adjacent j) (decide ((i.side j).2.kind ≠ .vac)) (decide (bold i j)) (i.center.2.req j)

def onFace (j : Bool) :=
  (requestsStep i j).on || decide (wishStep i j).live

/-- A newly advertised Member implies the full old guard, including the depth priority. -/
theorem wish_member (j : Bool) : wishStep i j = .member ↔ announces i j := by
  unfold wishStep
  split_ifs <;> simp_all

/-- Every emitted Member advertises to a present receiver, even if the raw vacancy flag has reset. -/
theorem face_member (j : Bool) (a : announces i j) : onFace i j = true := by
  rw [onFace,(wish_member i j).mpr a]
  simp [Kind.live]

/-- CORRECTED. The extents are passed on at every age, not only before the count, and they are never taken back.
So a germ cell always knows whether its arm once went on beyond it. -/
def endsStep (j : Bool) :=
  let x := i.center.2.sprout
  if x.kind = .germ ∧ i.adjacent j ∧ (i.side j).2.kind = .germ ∧
      (i.side j).2.sprout.addr.val = x.addr.val + sign j then
    (i.side j).2.ends j
  else x.ends j

def dirStep :=
  let x := i.center.2.sprout
  if x.kind = .germ ∧ ¬gGrowing x.toCell then
    if x.addr.val = center s then
      decide ((x.ends false).val = germEnd s false ∨
        ((x.ends true).val ≠ germEnd s true ∧ spanTo x.ends true ≤ spanTo x.ends false))
    else (i.side (decide (x.addr.val < center s))).2.dir
  else x.dir

/-- §14.12. Record both extents on entry to the last computation age.
At the proposed first growth call the sibling test must already see
the count that is going to be used on this stage. -/
def sizeStep (age : Age s) :=
  let x := i.center.2.sprout
  if x.kind = .germ ∧ age.val = x.age.val+1 ∧
      age.val + 1 = x.stageStart.val + (x.stageEnd.val-x.stageStart.val)/10 then report x.ends
  else x.size

end
end Gacs.Paper.Control
