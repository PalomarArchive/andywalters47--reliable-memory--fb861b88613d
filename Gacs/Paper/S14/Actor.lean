module

public import Gacs.Paper.S14.Ports

/-! Birth, Create and Non-germ-less, Algorithms 14.4–5,
Notation 14.3 and Definition 14.4. The neighborhood is
the one seen by the transition, after C10.10. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
set_option synthInstance.maxSize 1024

structure Actor (s : Level) extends Cell s where
  depth : Bool → Depth
  dying : Dying
  wish : Bool → Kind
  createWait : Bool → Counter p₀
  deriving Fintype

variable {s : Level} (u : Input (Actor s))

def basis : Input (Cell s) := ⟨u.center.toCell,fun j => (u.side j).toCell,u.adjacent⟩

def issue (j : Bool) := (u.side j).creating (!j) = true
def requested := ∃ j, issue u j
def isolated := ∀ j, (u.side j).kind = .vac
def birth := u.center.kind = .vac ∧ (isolated u ∨ requested u)

def birthKind := if birth u then Kind.latent else u.center.kind

def create : Actor s :=
  let flag := fun j => createFlag (u.adjacent j) (u.center.creating j) (u.center.createWait j)
  {u.center with
    creating := fun j => (flag j).1
    createWait := fun j => (flag j).2}

def observeDeath : Dying :=
  watchDying u.center.dying (fun j => (u.side j).kind ≠ .vac) (fun j => (u.side j).dying)

/-- Birth and the final clause of Create can only
turn Vac into Latent, either in an all-vacant view
or due to the incoming flag in the correct direction. -/
theorem newborn (v : u.center.kind = .vac) :
    (birthKind u = .latent ↔ isolated u ∨ requested u) ∧
    (birthKind u = .latent ∨ birthKind u = .vac) := by
  simp only [birthKind,birth,v,true_and]
  split <;> simp_all

/-- An observed adjacent link clears the outgoing
Creating bit on its own side on the next action. -/
theorem stop_request {j : Bool} (l : u.adjacent j) :
    (create u).creating j = false := by simp [create,createFlag,l]

/-- A flagged neighbor calls for a latent birth
even when its own death announcement is on. No extra
gate of Algorithm 14.6 has been used at this step. -/
theorem flagged (v : u.center.kind = .vac) {j : Bool} (a : issue u j) :
    birthKind u = .latent :=
  (newborn u v).1.mpr (Or.inr ⟨j,a⟩)

def stronger (j : Bool) (a b : Kind) :=
  b.strength < a.strength ∨ (a = b ∧ j = true)

def intended (j : Bool) := (u.side j).wish (!j)

def nonGermLess (j : Bool) :=
  stronger j (intended u j) u.center.kind ∧
    1 < ((u.side j).depth j).val ∧ (u.side j).dying.side j = false ∧
    ((u.side (!j)).kind = .vac ∨ stronger j (intended u j) (intended u (!j)))

/-- Equal proposals satisfy the strict-or-tie test
just for j=1, the neighbor on the right creating to the
left, as specified in (14.1). -/
theorem left_priority (j : Bool) (k : Kind) : stronger j k k ↔ j = true := by
  simp [stronger]

/-- For two occupied candidates the two nongerm
eligibility tests cannot both pass. -/
theorem unique_winner (l : (u.side false).kind ≠ .vac)
    (r : (u.side true).kind ≠ .vac) :
    ¬(nonGermLess u false ∧ nonGermLess u true) := by
  rintro ⟨a,b⟩
  have f := a.2.2.2.resolve_left r
  have g := b.2.2.2.resolve_left l
  simp [stronger] at f g
  rcases g with h|h
  · omega
  · rw [h] at f; omega

end
end Gacs.Paper.Fourteen
