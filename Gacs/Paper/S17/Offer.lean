module

public import Gacs.Paper.S14.Healed

/-! Lemma 17.2(4–5), also used in 15.12. Minimal caller
corrections to 14.19–21. The inward exception covers a loss
straddling the centre. The member wish is the request on a
present recipient. Vacancy uses the ordinary Creating flag.
A live weaker obstruction calls Die before passive animation. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level}

/-- The donor direction in the recipient's view. Outside the
central Δ neighbourhood the original direction is mandatory. -/
def directionOK (j : Bool) (x : Cell s) :=
  towards j x ∨ |x.addr.val-center s| ≤ (delta:ℤ)

def canGive (x : Repair s) (j : Bool) :=
  x.kind = .member ∧ ¬legitimate x.toCell (!j) ∧ directionOK j x.toCell ∧
  x.healing.val < healSpan ∧ x.decaying = false ∧
  ¬(x.doomed = true ∧ s.U - 2*s.Q < x.age.val) ∧ x.dying.self = false ∧
  1 < (x.depth j).val ∧ x.dying.side j = false

def memberWish (u : Input (Repair s)) (j : Bool) :=
  exposed (repairCells u) j ∧ canGive u.center (!j)

def announce (u : Input (Repair s)) (old : Bool → Kind) (j : Bool) :=
  if memberWish u j then Kind.member else old j

def effectiveActor (x : Actor s) : Actor s :=
  {x with creating := fun j => x.creating j || decide (x.wish j = .member)}

def acting (u : Input (Repair s)) : Input (Actor s) :=
  ⟨effectiveActor u.center.toActor,fun j => effectiveActor (u.side j).toActor,u.adjacent⟩

/-- The member beyond the recipient is leaving, and a full run of marks behind it leaves too. The recipient waits
until that member is gone. Otherwise a refilled pitch in the new period would clear its mark. -/
def barred (u : Input (Repair s)) (j : Bool) :=
  u.adjacent j = true ∧ u.adjacent (!j) = true ∧ (u.side j).kind = .member ∧ (u.side (!j)).kind = .member ∧
  (u.side (!j)).doomed = true ∧ s.U < (u.side (!j)).age.val + 50 ∧ towards j (u.side (!j)).toCell ∧
  (u.side j).addr.val = (u.side (!j)).addr.val + 2*sign j ∧
  ((u.side (!j)).trail (!j)).val = healSpan

def offer (u : Input (Repair s)) (j : Bool) :=
  canGive (u.side j) j ∧ (u.side j).wish (!j) = .member ∧ nonGermLess (acting u) j ∧ ¬barred u j

def reviver (u : Input (Repair s)) (j : Bool) (w : Counter p₁) :=
  if offer u j ∧ ((u.center.kind = .latent ∧ (waitStep true w).1 = true) ∨
    (u.center.kind.live ∧ u.center.kind ≠ .member)) then
    adapt (acting u) j else AdaptAction.none

def revivedCount (u : Input (Repair s)) (j : Bool) (w : Counter p₁) : Reach :=
  if h : offer u j ∧ reviver u j w = .animate then
    ⟨(u.side j).healing.val+1,Nat.succ_lt_succ h.1.1.2.2.2.1⟩
  else u.center.healing

variable (u : Input (Repair s)) (j : Bool) (w : Counter p₁)

/-- A received Member wish permits Adapt only on the live
donor's own non-dying record. -/
theorem permission_of_offer (q : offer u j) : permit (acting u) j := by
  exact ⟨q.1.2.2.2.2.2.2.1,by simp [Fourteen.issue,acting,effectiveActor,q.2.1]⟩

/-- The winner is unique under the printed strength comparison. -/
theorem one_offer : ¬(offer u false ∧ offer u true) := by
  rintro ⟨a,b⟩
  exact unique_winner (acting u) (by simp [acting,effectiveActor,a.1.1])
    (by simp [acting,effectiveActor,b.1.1]) ⟨a.2.2.1,b.2.2.1⟩

/-- On genuinely vacant input the additional caller does
nothing. Birth and Create see the raw Creating bit. -/
theorem no_revival (v : u.center.kind = .vac) : reviver u j w = .none := by
  simp [reviver,v,Kind.live]

/-- A proposed weaker live obstacle actually invokes 14.6(2),
independently of the passive timer. -/
theorem clear_weaker (q : offer u j) (v : u.center.kind.live) (m : u.center.kind ≠ .member) :
    reviver u j w = .die := by
  rw [reviver,ite_eq_left ⟨q,Or.inr ⟨v,m⟩⟩]
  rw [adapt,ite_eq_left (permission_of_offer u j q)]
  simp [acting,effectiveActor,v.1,v.2]

/-- Once the live blocker is gone, only a latent adjacent
recipient and a due invocation can receive the member. -/
theorem reviver_iff :
    reviver u j w = .animate ↔
    offer u j ∧ u.center.kind = .latent ∧ u.adjacent j ∧ w.val = 1 := by
  constructor
  · intro h
    unfold reviver at h
    split at h
    · rename_i b
      obtain ⟨_,m,a⟩ := (animate_iff _ _).mp h
      change u.center.kind = .latent at m
      exact ⟨b.1,m,a,(fires w).mp (b.2.resolve_right (fun r => r.1.2 m)).2⟩
    contradiction
  rintro ⟨q,v,a,b⟩
  rw [reviver,ite_eq_left ⟨q,Or.inl ⟨v,(fires w).mpr b⟩⟩]
  exact (animate_iff _ _).mpr ⟨permission_of_offer _ _ q,v,a⟩

/-- The exact donor and counting data used for swept sites
and the restoration fronts. The inward exception lies at
distance at most Δ from the donor's own centre. -/
theorem reviver_data (h : reviver u j w = .animate) :
    u.center.kind = .latent ∧ (u.side j).kind = .member ∧
    (u.side j).decaying = false ∧ (u.side j).healing.val < healSpan ∧
    (revivedCount u j w).val = (u.side j).healing.val+1 ∧
    (u.side j).dying.self = false ∧ u.adjacent j ∧
    (towards j (u.side j).toCell ∨ |(u.side j).addr.val-center s| ≤ (delta:ℤ)) ∧
    adapt (acting u) j = .animate := by
  obtain ⟨b,g,d,c⟩ := (reviver_iff _ _ _).mp h
  obtain ⟨a,_,f,m,l,_,k,_⟩ := b.1
  exact ⟨g,a,l,m,by simp [revivedCount,b,h],k,d,f,
    (animate_iff _ _).mpr ⟨permission_of_offer _ _ b,g,d⟩⟩

end
end Gacs.Paper.Seventeen
