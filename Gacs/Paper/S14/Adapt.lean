module

public import Gacs.Paper.S14.Actor

/-! Algorithm 14.6. Distinguish a potential creation
at a vacant argument from the update of an actual
cell, and distinguish erasing from calling Die. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)

inductive AdaptAction
  | none | potential | die | erase | animate
  deriving DecidableEq

variable {s : Level} (u : Input (Actor s)) (j : Bool)

def permit := (u.side j).dying.self = false ∧ issue u j

def adapt : AdaptAction :=
  if permit u j then
    if u.center.kind = .vac ∧ u.adjacent j then .potential
    else if u.center.kind ≠ .latent then .die
    else if ¬u.adjacent j then .erase
    else .animate
  else .none

/-- A dying neighbor cannot use Adapt to animate,
erase, kill or even advertise a potential birth.
Its Creating bit may still be raised in Create. -/
theorem refuse (a : (u.side j).dying.self = true) :
    adapt u j = .none := by simp [adapt,permit,a]

/-- The animation order requires exactly the old
latent kind, adjacency and the creator's own clear
death bit and raised request. -/
theorem animate_iff :
    adapt u j = .animate ↔
      permit u j ∧ u.center.kind = .latent ∧ u.adjacent j := by
  unfold adapt
  split_ifs <;> simp_all

/-- A nonadjacent creator with the two required
bits orders fast erasure of a latent obstacle. The
live case uses the slower Die subroutine. -/
theorem obstacle (p : permit u j) (n : ¬u.adjacent j) :
    (u.center.kind = .latent → adapt u j = .erase) ∧
    (u.center.kind.live → adapt u j = .die) := by
  simp only [adapt,p,n,ite_true]
  exact ⟨fun e => by simp [e],fun h => by simp [h.2]⟩

def obstacleEffect (w : Timer p₁) : Cell s × Option (Timer p₁) :=
  match adapt u j with
  | .die => dieAction u.center.toCell w
  | .erase => ({u.center.toCell with kind := .vac},some w)
  | _ => (u.center.toCell,some w)

/-- For live inputs, this subroutine can change
kind only via the last invocation of Die. -/
theorem die_only (w : Timer p₁) (a : u.center.kind.live) :
    (obstacleEffect u j w).1.kind =
      if permit u j ∧ left w = 1 then .latent else u.center.kind := by
  by_cases h : permit u j
  · have d : adapt u j = .die := by simp [adapt,h,a.1,a.2]
    simp only [obstacleEffect,d,(effect (by decide : 0 < p₁) _ w).1,h,true_and]
    split <;> rfl
  · simp [obstacleEffect,adapt,h]

/-- On the vacancy branch, an eligible adjacent
neighbor can be a potential creator. This is a test
of the virtual port, before applying D10.7. -/
theorem virtual (a : u.center.kind = .vac) (b : u.adjacent j) :
    adapt u j = .potential ↔ permit u j := by
  simp only [adapt,a,b,and_self,ite_true]
  split <;> simp_all

end
end Gacs.Paper.Fourteen
