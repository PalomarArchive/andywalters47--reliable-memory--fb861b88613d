module

public import Gacs.Paper.S14.Inhibited

/-! Other activation tests of §§12–14 on an
unexposed member. Include the Decay guard (15.1),
which §14.16 lists among the possible callers of Die.
No restriction on the measured depths, wishes,
Creating, Dying, or wait phases. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level} (u : Input (Repair s))

def decayCall := u.center.decaying = true ∧ anyExposed u

/-- With no exposure, neither Purge nor Decay
invokes Die. The same condition disables End-heal.
If all Healing counts vanish they stay zero and
Decaying resets even from a spurious true flag. -/
theorem safe_repair (d : Bool → Depth) (w : Counter p₂)
    (h : ¬anyExposed u)
    (v : ∀ j, (u.side j).healing.val = 0) :
    ¬purge (repairCells u) d ∧ ¬decayCall u ∧ endOffer u = none ∧
    control u w = (0,false,loaded p₂) := by
  have r : ∀ j, ¬endGuard u j := fun j k => h ⟨j,k.1⟩
  refine ⟨?_,fun k => h k.2,by simp [endOffer,r],cleared _ _ h ?_⟩
  · rintro ⟨j,b⟩
    exact h ⟨j,b.1⟩
  · rintro ⟨j,b⟩
    rw [v] at b; omega

/-- On a member the three possible calls to
Adapt in C14.16f all do nothing. A member can
neither be born vacant nor begin germ growth, and
an occupied adjacent link clears its Creating bit. -/
theorem member_actions (v : Input (Sprout s)) (j : Bool) (g : Bool)
    (w : Counter p₁) (q : Counter p₃) (r : Time)
    (m : u.center.kind = .member) (a : u.adjacent j)
    (k : v.center.kind = u.center.kind) :
    birthKind (repairActors u) = .member ∧
    (create (repairActors u)).creating j = false ∧
    healAction u j w = .none ∧
    (passiveOrder (repairActors u) j g q).1 = .none ∧
    germResponse v r j = .none ∧ gOffer v.center r j = none ∧
    passDominant v true = passDominant v false := by
  have l : u.center.kind.live := by simp [m,Kind.live]
  refine ⟨?_,stop_request _ a,blocked_heal _ _ _ l,untreated _ _ l _ _,?_,?_,?_⟩
  · simp [birthKind,birth,repairActors,m]
  · simp [germResponse,challenged,k,m]
  · simp [gOffer,k,m]
  · simp [passDominant,takeCoin,k,m]

def offstage (s : Level) (n : ℕ) := n = 0 ∨ shrinking s n

/-- At zero or inside the final shrinking
interval, neither Extend nor Grow sends an offer.
The computing, payload, dooming and Finish phases
are also inactive. Retrieval can be active at zero. -/
theorem sleeping (v : Input (Actor s)) (j : Bool) (g : Bool)
    (h : offstage s v.center.age.val) :
    propose v j g = none ∧ ¬computeStage s v.center.age.val ∧
    ¬payloadStage s v.center.age.val ∧ v.center.age.val ≠ s.process ∧
    ¬cut s v.center.age.val ∧ (retrieval s v.center.age.val ↔ v.center.age.val = 0) := by
  have e := stages s
  simp only [offstage,shrinking] at h
  have b : ¬taking v j g := by
    cases g <;> simp [taking,growth,extension] <;> omega
  simp only [propose,active,b,false_and,ite_false,computeStage,payloadStage,cut,retrieval]
  exact ⟨trivial,by omega⟩

def late (s : Level) : Age s :=
  ⟨s.stop+s.Q,by have e := (stages s).1; unfold Level.U; omega⟩

/-- At grow-end plus Q the age lies over 2Q
from either cut, is stable for every local field,
and is strictly inside the shrinking window. -/
theorem late_window (s : Level) :
    2*s.Q < (late s).val ∧ (late s).val+2*s.Q < s.U-1 ∧
    stable s (late s).val ∧ shrinking s (late s).val := by
  have e := stages s
  have d : s.growing + 9*s.Q = s.stop := rfl
  have f : s.stop+4*s.Q = s.U := rfl
  simp only [late,stable_iff,guardDates,Finset.mem_insert,Finset.mem_singleton,
    gap,delta,shrinking]
  refine ⟨by omega,by omega,?_,by omega⟩
  intro t h
  omega

end
end Gacs.Paper.Fourteen
