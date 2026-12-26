module

public import Gacs.Paper.S14.ColdCost

/-! Definition 14.12, Algorithms 14.18–14.20.
At a latent center the visible donor has no sibling
in the direction of this latent body in the clean
adjacent case. This is the case relevant to animation.
The direction test is from the target toward the
donor colony's center. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)

abbrev Reach := Fin (healSpan+1)
set_option synthInstance.maxSize 2048
structure Repair (s : Level) extends Actor s where
  healing : Reach
  decaying : Bool
  /-- The run of marks on either side, read from the controller. -/
  trail : Bool → ↥(Set.Icc 1 healSpan)
  deriving Fintype

variable {s : Level} (u : Input (Repair s)) (j : Bool)

def repairActors : Input (Actor s) :=
  ⟨u.center.toActor,fun d => (u.side d).toActor,u.adjacent⟩

def repairCells := basis (repairActors u)

def towards (x : Cell s) :=
  if j then x.addr.val ≤ center s else center s ≤ x.addr.val

def exposedDonor :=
  (u.side j).kind.live ∧ ¬legitimate (u.side j).toCell (!j)

/-- For a view of an actual donor with a latent
recipient on the intended side, its exposure test
reduces to its own legitimate-boundary test. A
nonadjacent port also cannot be a sibling there. -/
theorem donor_test (v : Input (Cell s)) (d : v.center = (u.side j).toCell)
    (b : ¬v.adjacent (!j) ∨ ¬(v.side (!j)).kind.live) :
    exposed v (!j) ↔ exposedDonor u j := by
  have p : ¬paired v (!j) := fun g => b.elim (fun f => f g.1) (fun f => f g.2.2.1)
  simp [exposed,exposedDonor,p,d]

def acceptHeal :=
  (u.side j).healing.val < healSpan ∧ exposedDonor u j ∧
  (u.side j).decaying = false ∧ (u.side j).kind = .member ∧
  ¬((u.side j).doomed = true ∧ s.U - 2*s.Q < (u.side j).age.val) ∧
  towards j (u.side j).toCell ∧ nonGermLess (repairActors u) j

def healingSide : Option Bool :=
  if acceptHeal u false then some false
  else if acceptHeal u true then some true
  else none

/-- The two acceptance tests are mutually
exclusive once their member tests pass. -/
theorem unique_heal : ¬(acceptHeal u false ∧ acceptHeal u true) := by
  rintro ⟨a,b⟩
  have l := a.2.2.2.1
  have r := b.2.2.2.1
  exact unique_winner (repairActors u) (by simp [repairActors,l]) (by simp [repairActors,r])
    ⟨a.2.2.2.2.2.2,b.2.2.2.2.2.2⟩

/-- The cfor action therefore selects exactly the
eligible direction if there is one. -/
theorem picks_heal :
    healingSide u = some j ↔ acceptHeal u j := by
  have z := unique_heal u
  cases j <;> unfold healingSide <;> split_ifs <;> simp_all

def healCall (w : Counter p₁) :=
  u.center.kind = .latent ∧ (waitStep true w).1 = true ∧ healingSide u = some j

def healAction (w : Counter p₁) :=
  if healCall u j w then adapt (repairActors u) j else AdaptAction.none

def receiveNumber (w : Counter p₁) : Reach :=
  if h : healCall u j w then
    ⟨(u.side j).healing.val+1,Nat.succ_lt_succ (((picks_heal _ _).mp h.2.2).1)⟩
  else u.center.healing

/-- Any call, even one refused inside Adapt,
writes the number one higher than the donor's
number under the literal assignment of 14.20. -/
theorem receives_number (w : Counter p₁) (b : healCall u j w) :
    (receiveNumber u j w).val = (u.side j).healing.val + 1 ∧
    (u.side j).healing.val < healSpan ∧ exposedDonor u j := by
  have e := (picks_heal _ _).mp b.2.2
  exact ⟨by simp [receiveNumber,b],e.1,e.2.1⟩

/-- A Heal animation can only use a latent
recipient, an adjacent donor, its actual creating
bit, the caller's full test and a due timer. -/
theorem heal_animates (w : Counter p₁) :
    healAction u j w = .animate ↔
      u.center.kind = .latent ∧ w.val = 1 ∧ acceptHeal u j ∧
      permit (repairActors u) j ∧ u.adjacent j := by
  have a := animate_iff (repairActors u) j
  change _ ↔ _ ∧ u.center.kind = .latent ∧ u.adjacent j at a
  simp only [healAction,healCall,fires,picks_heal]
  split <;> simp_all

end
end Gacs.Paper.Fourteen
