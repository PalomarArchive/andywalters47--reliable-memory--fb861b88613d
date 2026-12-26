module

public import Gacs.Paper.S14.Occupied

/-! Application audit of C13.10, C14.10 and C14.16
for the stationary profile. Transfer from the local
fields to a trajectory of a complete transition table
still needs the rest of the simulation. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level} (u : Input (Repair s)) (v : Input (Sprout s))

/-- The printed and donor-based local maintenance
rules both leave any constant record untouched.
Neither the age nor the depth counters are restricted. -/
theorem uniform_record {α : Type} (c : Track α) (b : Bool → Track α)
    (l : Bool → Prop) (t : Prop) (h : ∀ j, (b j).field = c.field) :
    (printed c b l t).field = c.field ∧ (maintain c b l t).field = c.field := by
  refine ⟨?_,copied _ _ _ _ _ rfl (fun j _ => h j)⟩
  simp [printed,h]

/-- These are the guard and output conclusions
of the original subrules. Only their observable
structural effects are tested. -/
structure Halted (r : Time) : Prop where
  birthStays : birthKind (repairActors u) = .member
  purgeOff : ¬ purge (repairCells u) u.center.depth
  decayOff : ¬ decayCall u
  endOff : endOffer u = none
  nextHealing : ∀ w, control u w = (0,false,loaded p₂)
  nextMark : ∀ w, (freeze (repairCells u) w).1 = u.center.frozen
  marchOff : ∀ w, (march (repairCells u) w).1 = u.center.toCell
  syncOff : healSync (repairCells u) u.center.depth = u.center.toCell
  stageOff : stageUpdate u.center.toCell = u.center.toCell
  germOff : passGermSize v = v.center ∧ ∀ k, passDominant v k = v.center.dominant
  cutOff : ¬ cut s u.center.age.val
  computeOff : ¬ computeStage s u.center.age.val
  payloadOff : ¬ payloadStage s u.center.age.val
  noDoom : u.center.age.val ≠ s.process
  requests : ∀ j, (create (repairActors u)).creating j = false ∧
    (∀ w, healAction u j w = .none) ∧ (∀ g w, (passiveOrder (repairActors u) j g w).1 = .none) ∧
    (∀ g, propose (repairActors u) j g = none) ∧ germResponse v r j = .none ∧
    gOffer v.center r j = none

variable (a : Age s) (z : ℤ) (r : Time)

/-- At a common off-stage age, arbitrary timers,
depths and wishes cannot dislodge the stationary
profile through any of these guards. The result
includes age zero and the stable late age of p.166. -/
theorem all_active (t : repairCells u = tiled a reach z)
    (e : onActors v = repairActors u) (h : offstage s a.val)
    (b : ∀ j, (u.side j).healing.val = 0) : Halted u v r := by
  have m : u.center.toCell = tile a reach z := congrArg Ten.Input.center t
  have k : u.center.kind = .member :=
    congrArg (fun x : Cell s => x.kind) m
  have g : v.center.kind = u.center.kind :=
    congrArg (fun f : Input (Actor s) => f.center.kind) e
  have j : ∀ d, u.adjacent d = true :=
    fun d => congrArg (fun f : Input (Cell s) => f.adjacent d) t
  have p := fun d => member_actions u v d
  have e₁ := fun d => p d false (loaded p₁) (loaded p₃) r k (j d) g
  have f : ¬ anyExposed u := by
    rintro ⟨d,l⟩
    rw [t] at l
    exact tile_unexposed _ _ _ _ l
  have l := fun w => safe_repair u u.center.depth w f b
  have q : offstage s (repairActors u).center.age.val := by
    change offstage s u.center.toCell.age.val
    rw [m]; exact h
  have c := (sleeping _ false false q).2
  refine ⟨(e₁ false).1,(l 0).1,(l 0).2.1,(l 0).2.2.1,fun w => (l w).2.2.2,
    ?_,?_,?_,?_,?_,c.2.2.2.1,c.1,c.2.1,c.2.2.1,?_⟩
  · intro w
    change _ = u.center.toCell.frozen
    rw [t,m,tile_signal _ _ _ _ (fun i => False.elim ((by decide : reach ≠ 0) i))]
    exact ramp_holds _ (by omega) _
  · intro w
    rw [t,m]; exact (tile_clocks _ _ _ w u.center.depth).1
  · rw [t,m]; exact (tile_clocks _ _ _ 0 u.center.depth).2
  · simp [stageUpdate,k]
  · simp [passGermSize,passing,passDominant,takeCoin,g,k]
  · intro d
    exact ⟨(e₁ d).2.1,fun w => (p d false w 0 r k (j d) g).2.2.1,
      fun o w => (p d o 0 w r k (j d) g).2.2.2.1,fun o => (sleeping _ d o q).1,
      (e₁ d).2.2.2.2.1,(e₁ d).2.2.2.2.2.1⟩

end
end Gacs.Paper.Fourteen
