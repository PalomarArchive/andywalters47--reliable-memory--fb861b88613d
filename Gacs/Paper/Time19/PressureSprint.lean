module

public import Gacs.Paper.Time19.PressureClockLinkGoal

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {s : Level} {i : Input (Control.S s)} {d : D s} {r : Bool}
theorem marchData (step : Follows i d) (old : i.center.2.kind = .germ) (on : d.kind = .germ) :
    d.core.val.age = (march (cells i) i.center.2.marchWait).1.age ∧
    d.marchWait = marchClock i := by
  have alive : i.center.2.kind.live := by simp [old,Kind.live]
  have live : d.kind.live := by simp [on,Kind.live]
  have prev : ¬ending i := ((step.survivor alive live).2.resolve_right
    (fun q => by have wrong := step.kind.symm.trans on; rw [q.2.2] at wrong; exact Kind.noConfusion wrong)).1
  have age := (readout step old on).2.1
  rw [ageOut,ite_eq_right (fun u => Kind.noConfusion (old.symm.trans u.1)),movement,marchStep_eq] at age
  refine ⟨age,?_⟩
  obtain ⟨_,eq⟩ := step.on live.1
  rw [eq]
  have fixed : continuing i (change i) := ⟨alive,step.kind ▸ live⟩
  unfold put
  split <;> simp only [Control.assembled,ite_eq_left fixed,ite_eq_right prev]

theorem marchPaid (moved : (march (cells i) i.center.2.marchWait).1 ≠ (cells i).center) :
    marchClock i = loaded p₁ :=
  march_fires i ((Thirteen.moves ..).mp moved).1 ((Thirteen.moves ..).mp moved).2

theorem marchRegular (old : i.center.2.kind = .germ)
    (off : i.center.2.core.val.age.val < s.U-2 ∨ Seventeen.pause < i.center.2.marchWait.val) :
    marchClock i = Seventeen.resumed (cells i) i.center.2.marchWait := by
  have no : ¬paidCut i := fun q => Kind.noConfusion (old.symm.trans q.2.1)
  rcases off with young|high
  · rw [march_early i young,ite_eq_right no,movement,marchStep_eq]
    rfl
  rw [march_high i high,ite_eq_right no,movement,marchStep_eq]
  rfl

def sprint (a n : ℕ) (d : D s) :=
  d.kind = .germ ∧ (d.core.val.age.val ≤ a ∨
    (d.core.val.age.val ≤ a+1 ∧ p₁ ≤ d.marchWait.val+n))

theorem sprint.step {a n : ℕ} (h : sprint a n i.center.2) (early : n < 40)
    (act : Follows i d) (on : d.kind = .germ) : sprint a (n+1) d := by
  obtain ⟨read,count⟩ := marchData act h.1 on
  have budget := march_spent i
  rw [←count] at budget
  refine ⟨on,?_⟩
  by_cases moved : (march (cells i) i.center.2.marchWait).1 = (cells i).center
  · rw [moved] at read
    rw [read]
    change i.center.2.core.val.age.val ≤ a ∨
      (i.center.2.core.val.age.val ≤ a+1 ∧ p₁ ≤ d.marchWait.val+(n+1))
    rcases h.2 with same|⟨one,left⟩
    · exact .inl same
    exact .inr ⟨one,by omega⟩
  have age := advance (i:=i) h.1
  rw [←(readout act h.1 on).2.1] at age
  have fired := ((Thirteen.moves _ _).mp moved).1
  have reset := count.trans (marchPaid moved)
  rw [reset]
  have pos : p₁ = 132 := rfl
  rcases h.2 with now|⟨_,paid⟩
  · exact .inr ⟨by omega,Nat.le_add_right _ _⟩
  omega

theorem earlyClock {g : Goal} {e : Round g} {y : ℤ} {u : Time} (seed : Seeded)
    (space : near (installed g).plan e.j.n e.x y) (cap : u ≤ e.stop)
    (live : (e.j.data y u).kind = .germ) :
    (e.j.data y u).core.val.age.val < e.j.s.U-2 := by
  have bound := beforeCompute g e (seed g e.j) (room1024 e) y space u cap live
  obtain ⟨_,_,_,_,_,_⟩ := stages e.j.s
  omega

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
