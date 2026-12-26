module

public import Gacs.Paper.Control.Living

/-! §§15.16 and 17.2 require every occupation of a dormant cell to be either a p.134 start or an actual adjacent activation. The selected winner and its old clock determine the copied fields. A nonadjacent winner erases the obstacle. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level} (i : Input (S s))

def disappear (s : Level) : Edit s :=
  ⟨(blankData s).core,fresh _,loaded _,0⟩

/-- Algorithms 14.4–5 specify the newborn kind but leave its
color open. For §21.4, a requested birth reads the issuing
neighbor, using left priority on a tie. The isolated case
retains the former default. This does not alter retirement. -/
def birthColor :=
  if ((i.side false).2.req true).on then ((cells i).side false).color
  else if ((i.side true).2.req false).on then ((cells i).side true).color
  else (cells i).center.color

def freshLatent : Edit s :=
  let child : Cell s := {(cells i).center with kind := .latent, color := birthColor i}
  ⟨⟨child,trivial⟩,fresh _,loaded _,0⟩

def birthEdit : Edit s :=
  if birth (requests i) then freshLatent i else disappear s

def seedCell : goodCell s :=
  let x := (cells i).center
  let a := zeroAge s
  let one : GSize s := ⟨1,by have := (stages s).1; omega⟩
  ⟨{ x with
      toHead := Twelve.germ x.toHead
      size := one
      stageStart := a
      stageEnd := stageUntil a one
      dominant := false
      growing := fun _ => false
      creating := fun _ => false
      frozen := Fourteen.blank },trivial⟩

def germStart : Edit s := ⟨seedCell i,fresh _,loaded _,0⟩

def slot (j : Bool) := ((front i).side j).addr.val - sign j

/-- A Member offer originates strictly inside the relevant boundary. Therefore
the child's computed address is legal even for a damaged donor letter. -/
theorem room (j : Bool) (q : Seventeen.offer (read i) j) : innerAddr s (slot i j) := by
  have m : ((front i).side j).kind = .member := q.1.1
  have v := legal_actor (i.side j)
  change Twelve.legal ((front i).side j).toHead at v
  have b : innerAddr s ((front i).side j).addr.val := by
    simpa [Twelve.legal,m] using v
  have t : ¬endCell (!j) ((front i).side j).toHead := fun f => q.1.2.1 (Or.inl ⟨m,f⟩)
  unfold endCell index at t
  rw [Int.emod_eq_of_lt b.1 b.2] at t
  cases j <;> simp [slot,innerAddr,endAddr,sign] at b t ⊢ <;> omega

def memberAddr (j : Bool) (q : Seventeen.offer (read i) j) : Address s :=
  ⟨slot i j,by
    have a := room i j q
    unfold innerAddr at a
    rw [Set.mem_Ico]
    omega⟩

def installed (j : Bool) (q : Seventeen.offer (read i) j) : Edit s :=
  ⟨⟨animate (cells i).center ((cells i).side j) .member (memberAddr i j q),
    room i j q⟩,fresh _,loaded _,
    ⟨((read i).side j).healing.val+1,Nat.succ_lt_succ q.1.2.2.2.1⟩⟩

def waiting : Edit s :=
  ⟨i.center.2.core,i.center.2.death,(waitStep true i.center.2.passive).2,0⟩

def takeMember (j : Bool) (q : Seventeen.offer (read i) j) : Edit s :=
  if i.center.2.death.dying = false then germStart i
  else if i.adjacent j then
    if i.center.2.passive.val = 1 then installed i j q else waiting i
  else disappear s

def receive (j : Bool) (k : Kind) (whenInvalid : Edit s) : Edit s :=
  if i.adjacent j then
    if b : slot i j ∈ Set.Ico (-(2*(s.Q:ℤ))) (3*(s.Q:ℤ)) then
      let child := animate (cells i).center ((cells i).side j) k ⟨slot i j,b⟩
      if c : Twelve.legal child.toHead ∧ Fourteen.compatible ((cells i).side j) j k then
        ⟨⟨child,c.1⟩,fresh _,loaded _,0⟩
      else whenInvalid
    else whenInvalid
  else disappear s

/-- A germ takes a latent cell only of its own color, and across a gap only an unmarked one, as for `rival`. -/
def gOrder (j : Bool) :=
  ((front i).side j).kind = .germ ∧ ((front i).side j).wish (!j) = .germ ∧ permit (front i) j ∧ cedes i j

scoped instance test_gOrder (j : Bool) : Decidable (gOrder i j) := by
  unfold gOrder
  infer_instance

/-- A growth sender on side j addresses this dormant cell, which is marked to retire. -/
def growClaim (j : Bool) := i.center.2.death.dying = true ∧ ∃ g, extRequest i j g

scoped instance test_growClaim (j : Bool) : Decidable (growClaim i j) := by
  unfold growClaim
  infer_instance

def growHeld : Edit s := ⟨i.center.2.core,i.center.2.death,loaded _,0⟩

/-- The claim comes from an arm of either kind, growth or channel. Beside its sender the claimed cell waits for the timer of this arm. Off the
grid of its sender it leaves at once, still behind the test `clears`. -/
def growYield (j : Bool) (e : Edit s) : Edit s :=
  if growClaim i j then
    if i.adjacent j then if ∃ g, dueExt i j g then e else growHeld i else disappear s
  else e

def plainOther : Edit s :=
  if dueExt i false false then receive i false (.channel true) (germStart i)
  else if dueExt i true false then receive i true (.channel false) (germStart i)
  else if dueExt i false true then receive i false (.growth true) (germStart i)
  else if dueExt i true true then receive i true (.growth false) (germStart i)
  -- A latent site can have two live Germ requests at once.
  -- Do not assign it to the strictly losing donor.
  else if gOrder i false ∧ ¬(gOrder i true ∧
      gLess true (i.side false).2.sprout (i.side true).2.sprout) then receive i false .germ (germStart i)
  else if gOrder i true then receive i true .germ (germStart i)
  else if i.center.2.death.dying ∧ ∃ j g, extRequest i j g then
    ⟨i.center.2.core,i.center.2.death,loaded _,0⟩
  else germStart i

def other : Edit s := growYield i false (growYield i true (plainOther i))

theorem other_free (no : ∀ j, ¬growClaim i j) : other i = plainOther i := by
  simp only [other,growYield,no,ite_false]

/-- No arm request: the wake action is the plain one. -/
theorem other_quiet (no : ∀ j g, ¬extRequest i j g) : other i = plainOther i :=
  other_free i fun j h => h.2.elim (no j)

/-- A cell which is not marked wakes by the plain action. -/
theorem other_fresh (d : i.center.2.death.dying = false) : other i = plainOther i :=
  other_free i fun _ h => Bool.false_ne_true (d.symm.trans h.1)

def prefer : Edit s :=
  if l : Seventeen.offer (read i) false then takeMember i false l
  else if r : Seventeen.offer (read i) true then takeMember i true r
  else other i

/-- The §14.6 permission to remove a misaligned remnant is an
actual vacancy request. A Member wish alone can pressure a live
obstacle, but cannot be used by §21.3 to fill a hole. Use the
same pre-Finish margin as the §17.2 donor check. -/
def able (d : D s) (j : Bool) :=
  d.kind.live ∧ d.death.dying = false ∧ settled (d.req (!j)) ∧
    ((d.kind = .member ∧ d.core.val.doomed = false) ∨ d.core.val.age.val ≤ s.U - 2*s.Q)

def clears := ∃ j, i.adjacent j = false ∧ able (i.side j).2 j

scoped instance test_clears : Decidable (clears i) := by
  unfold clears able settled
  infer_instance

/-- An unlike germ is in sight. -/
def strange := ∃ j, (i.side j).2.kind = .germ ∧ ¬alike i j

scoped instance test_strange : Decidable (strange i) := by
  unfold strange
  infer_instance

/-- Keep the selected wake action on all nonvacant outputs.
A fresh latent starts a germ. A marked remnant holds its
passive timer until a genuine sender can replace it.
Beside an unlike germ it does not wait but is a germ again. -/
def dormant : Edit s :=
  if (prefer i).kind = .vac then
    if i.center.2.death.dying = false then germStart i
    else if clears i then prefer i
    else if strange i then germStart i else waiting i
  else prefer i

def change : Edit s :=
  if i.center.2.kind = .vac then birthEdit i
  else if i.center.2.kind = .latent then dormant i
  else living i

/-- The competing-direction test selects the same wake action as each qualifying bidder. -/
theorem prefer_winner (j : Bool) (q : Seventeen.offer (read i) j) :
    prefer i = takeMember i j q := by
  cases j
  · exact dite_eq_left q
  have g : ¬Seventeen.offer (read i) false := fun f => one_offer _ ⟨f,q⟩
  rw [prefer,dite_eq_right g,dite_eq_left q]

/-- Adjacent installation is unchanged. For a misaligned
blocker a ready issuer on either side pays for the clearing. -/
theorem dormant_winner (l : i.center.2.kind = .latent) (j : Bool) (q : Seventeen.offer (read i) j)
    (a : i.adjacent j = true ∨ clears i) :
    dormant i = takeMember i j q := by
  rw [dormant,prefer_winner i j q]
  split
  · rename_i gone
    split
    · rename_i g
      rw [takeMember,ite_eq_left g]
    rename_i g
    rw [ite_eq_left (show clears i from ?_)]
    rcases a with n|n
    · rw [takeMember,ite_eq_right g,ite_eq_left n] at gone
      split at gone
      · exact False.elim (Kind.noConfusion (show Kind.member = .vac from gone))
      exact False.elim (Kind.noConfusion (show Kind.latent = .vac from
        l.symm.trans gone))
    exact n
  rfl

end
end Gacs.Paper.Control
