module

public import Gacs.Paper.Gap15.Service

/-! G, §§15.12 and 15.16. Compare reset delays in the same 14.22 assignment. Durations above one are a conditional timing repair, not a claim about the printed schedule. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n : ℕ} {b : Boundary p n}

variable {m : ℕ}

/-- Test the time needed for the final assignment in 14.22.
Only the Healing field is delayed. Decaying and the exposure
timer keep their existing semantics on every branch. A
one-call timer loaded at its default gives the instant write. -/
def clearStep (u : Ten.Input (Repair s)) (delay : Counter markDelay)
    (w : Counter m) : Reach × Bool × Counter markDelay × Counter m :=
  let fire := waitStep (decide (¬anyExposed u ∧ ¬Fourteen.higher u)) w
  let z := repairControl u delay
  (if fire.1 then 0 else u.center.healing,z.2.1,z.2.2,fire.2)

/-- At delay one and the ordinary loaded state, the assignment
is exactly the three old fields and a reloaded counter. -/
theorem instant (u : Ten.Input (Repair s)) (delay : Counter markDelay) :
    clearStep u delay (loaded 1) =
      ((repairControl u delay).1,(repairControl u delay).2.1,
        (repairControl u delay).2.2,loaded 1) := by
  by_cases e : anyExposed u
  · simp [clearStep,e,waitStep,(slow_mark _ delay e).1]
  by_cases f : Fourteen.higher u
  · simp [clearStep,e,f,waitStep,load_mark _ delay (.inr f)]
  simp [clearStep,e,f,waitStep,clear_mark _ _ e f,loaded]

/-- A timing assumption about local writes, including the
initial load at 14.20 activation. It says nothing about
lifetimes, other sites, grants made, or overall displacement. -/
structure ClearClock (p : Fields A) (m : ℕ) where
  wait : S → Counter m
  birth : ∀ i z, Ten.produced A.M.L A.M.Tr i z → (A.F i.center).kind = .latent →
    (A.F z).kind = .member → wait z = loaded m
  /-- Normalization may change only a fictitious table input.
  Every physical input must use the actual read verbatim. -/
  update : ∀ i z, Ten.produced A.M.L A.M.Tr i z → (p.repair i.center).kind.live →
    (p.repair z).kind.live → ∃ r : Ten.Input S, r.center = i.center ∧
    (Fields.physical (A := A) i → r = i) ∧ clearStep (p.input r) (p.delay i.center) (wait i.center) =
      ((p.repair z).healing,(p.repair z).decaying,p.delay z,wait z)

namespace ClearClock

/-- The literal instantaneous control rule instantiates the
same family, with one timing unit. -/
def original (h : p.controls) : ClearClock p 1 where
  wait := fun _ => loaded 1
  birth := fun _ _ _ _ _ => rfl
  update := by
    intro i z w f g
    refine ⟨i,rfl,fun _ => rfl,?_⟩
    rw [instant,h i z w f g]

variable (c : ClearClock p m)

include c in
/-- Every timer length gives the same local assignments on
exactly the two branches used by the sustained-edge proof. -/
theorem active : p.activeWrites := by
  intro i z k real e g u
  obtain ⟨r,_,a,w⟩ := c.update _ _ k e g
  rw [a real] at w
  have a : ¬(¬anyExposed (p.input i) ∧ ¬Fourteen.higher (p.input i)) :=
    fun y => u.elim y.1 y.2
  have b : (repairControl (p.input i) (p.delay i.center)).1 =
      (p.input i).center.healing := load_mark _ _ u
  have y := congrArg (fun t => (t.1,t.2.1,t.2.2.1)) w
  simp only [clearStep,decide_eq_false a,waitStep] at y
  rw [←b] at y
  exact y

include c in
/-- While at least two calls are still required no legal
live-to-live write can erase the load or spend more than
one unit of the clearing timer. -/
theorem step {u z : S} (e : permittedWrite A u z) (l : (A.F u).kind.live)
    (k : (A.F z).kind.live) (a : 1 < (c.wait u).val) :
    (p.repair z).healing = (p.repair u).healing ∧ (c.wait u).val ≤ (c.wait z).val+1 := by
  obtain ⟨i,rfl,s₀⟩ := e
  obtain ⟨r,ctr,_,y⟩ := c.update _ _ s₀ (by rw [p.actor]; exact l) (by rw [p.actor]; exact k)
  let flag := decide (¬anyExposed (p.input r) ∧ ¬Fourteen.higher (p.input r))
  have b : (waitStep flag (c.wait i.center)).1 = false := by
    apply Bool.eq_false_iff.mpr
    cases flag
    · simp [waitStep]
    intro y; rw [fires] at y; omega
  have z₀ := congrArg Prod.fst y
  have z₁ := congrArg (fun x => x.2.2.2) y
  change (if (waitStep flag (c.wait i.center)).1 then 0 else
    (p.repair r.center).healing) = (p.repair z).healing at z₀
  change (waitStep flag (c.wait i.center)).2 = c.wait z at z₁
  rw [b,ctr] at z₀
  refine ⟨z₀.symm,?_⟩
  rw [←z₁]
  have := (c.wait i.center).isLt
  unfold waitStep; split_ifs <;> simp only [loaded] <;> omega
end ClearClock

end
end Gacs.Paper.Gap15
