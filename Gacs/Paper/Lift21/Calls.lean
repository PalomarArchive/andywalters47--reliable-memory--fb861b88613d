module

public import Gacs.Paper.Lift21.Phase
public import Gacs.Paper.S14.Accept

/-! D → 21.9–11. Wire Algorithms 14.14–16 to the local age windows and actual adjacent wishes during the contest. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

open Twelve Thirteen Fourteen

variable {s : Level} (x : Sprout s) (r : Time)

/-- Use the p.137 time scale in the local age unit of S14.LocalAge. -/
theorem offset_units : allowance x (r/s.high) = localCost x r := by
  have t := (limits s).2.2.1.trans_le (limits s).2.2.2.1
  unfold Fourteen.allowance tau localCost
  rw [show 5*(r/s.high)*(((p₂:Time)+1)*s.high) =
    5*(r/s.high*s.high)*((p₂:Time)+1) by ring,div_mul_cancel₀ _ t.ne']

/-- At the central address use the computed shorter direction.
Away from it retain the outward sign of Algorithm 14.14. -/
def sendsTo :=
  if x.addr.val = center s then x.dir else attempt x

def offerAt (j : Bool) : Option Kind :=
  if x.kind = .germ ∧ j = sendsTo x then
    if gProposal x (r/s.high) j then some .germ else some .latent
  else none

/-- The end is physically able to offer in direction j apart
from the two age-window tests. -/
def freeEnd (j : Bool) :=
  x.kind = .germ ∧ x.age.val < s.stop ∧
  germEnd s false < x.addr.val ∧ x.addr.val < germEnd s true ∧
  j = x.dir ∧ (x.addr.val ≠ center s → j = attempt x) ∧
  centerDist x.toCell < x.size.val

/-- Every eligible end sends the actual germ wish in its window. -/
theorem sends {j : Bool} (f : freeEnd x j) (g : pushWindow x r) :
    offerAt x r j = some .germ := by
  obtain ⟨k,a,l,h,t,d,e⟩ := f
  have dir : j = sendsTo x := by unfold sendsTo; split <;> first | exact t | apply d; assumption
  have v : gActive x (r/s.high) := by rw [gActive,offset_units]; exact g
  exact (ite_eq_left (show x.kind = .germ ∧ j = sendsTo x from ⟨k,dir⟩)).trans
    (ite_eq_left (show gProposal x (r/s.high) j from ⟨v,a,l,h,t,e⟩))

variable (u : Ten.Input (Sprout s)) (j : Bool)

/-- The live wish used by 14.16 authorizes its own adjacent
response. The dying-donor guard remains. No field is written
or stored by this local reading of the permission. -/
def asRequest : Ten.Input (Sprout s) :=
  {u with side := fun i =>
    {u.side i with creating := fun k =>
      ((u.side i).creating k) || (u.adjacent i && decide ((u.side i).wish k = .germ))}}

def action := germResponse (asRequest u) (r/s.high) j

def waitingOn := u.adjacent j = true ∧ (u.side j).dying.self = false ∧
  (u.side j).wish (!j) = .germ

/-- An adjacent germ wish from a donor that is staying alive
passes the permission gate even if the vacant-site counter is off. -/
theorem requested (h : waitingOn u j) : permit (onActors (asRequest u)) j := by
  refine ⟨h.2.1,?_⟩
  change ((u.side j).creating (!j) || (u.adjacent j &&
    decide ((u.side j).wish (!j) = .germ))) = true
  simp [h.1,h.2.2]

/-- On a latent site the same request calls animation. -/
theorem takes_latent (h : waitingOn u j) (v : u.center.kind = .latent) :
    action r u j = .animate :=
  (germ_animate _ _ _).mpr ⟨v,h.2.2,requested u j h,h.1⟩

/-- For an occupied germ both comparisons still have to pass,
together with the age, color and physical proximity tests. -/
theorem takes_live (h : waitingOn u j) (v : u.center.kind = .germ)
    (k : yieldWindow u.center r) (f : gFit j u.center (u.side j))
    (o : gLess j u.center (u.side j)) (p : gLess j (u.side (!j)) (u.side j)) :
    action r u j = .die := by
  have a : (asRequest u).center.kind.live := by change u.center.kind.live; simp [v,Kind.live]
  have b : gPassive u.center (r/s.high) := by rw [gPassive,offset_units]; exact k
  exact (germ_die _ _ _ a).mpr ⟨v,h.2.2,⟨b,f,o,p⟩,requested u j h⟩

end
end Gacs.Paper.Lift21
