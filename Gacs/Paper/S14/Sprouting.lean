module

public import Gacs.Paper.S14.Contest

/-! End of p.137 and Algorithms 14.13–14.15, with
the actual τ₂ in (12.4). λ is supplied explicitly.
The center's sign zero in 14.13 denotes itself. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)

variable {s : Level} (u : Input (Sprout s)) (x : Sprout s)

def takeCoin := x.kind = .germ ∧ x.addr.val = center s ∧ x.age = x.stageStart

def passDominant (rand : Bool) :=
  if takeCoin u.center then rand
  else if u.center.kind ≠ .germ ∨ u.center.addr.val = center s then u.center.dominant
  else (u.side (decide (u.center.addr.val < center s))).dominant

/-- The coin matters exactly on a center read of
a stage-start age. Repeated calls with that same age
each read the coin. -/
theorem reads_coin : passDominant u false ≠ passDominant u true ↔ takeCoin u.center := by
  by_cases h : takeCoin u.center <;> simp [passDominant,h]

/-- A noncentral germ cell copies the bit from
the neighbor toward the center in one action. -/
theorem pass_bit (j : Bool) (k : u.center.kind = .germ)
    (h : outward u.center.toCell j) (rand : Bool) :
    passDominant u rand = (u.side (!j)).dominant := by
  unfold outward at h
  cases j
  · change u.center.addr.val < center s at h
    simp [passDominant,takeCoin,k,ne_of_lt h,h]
  · change center s < u.center.addr.val at h
    simp [passDominant,takeCoin,k,ne_of_gt h,not_lt_of_ge h.le]

variable (r : Time)

def allowance := 5*r*tau p₂ s.high*(centerDist x.toCell).toNat

def gActive :=
  gGrowing x.toCell ∧ (x.age.val:Time) + s.plan.R*x.size.val/10 <
    (x.stageEnd.val:Time) + allowance x r

def gPassive :=
  gGrowing x.toCell ∧ (x.age.val:Time) + allowance x r < x.stageEnd.val

def attempt := decide (center s < x.addr.val)

def gProposal (j : Bool) :=
  gActive x r ∧ x.age.val < s.stop ∧
  germEnd s false < x.addr.val ∧ x.addr.val < germEnd s true ∧
  j = x.dir ∧ centerDist x.toCell < x.size.val

def gOffer (j : Bool) : Option Kind :=
  if x.kind = .germ ∧ j = attempt x then
    if gProposal x r j then some .germ else some .latent
  else none

/-- The strict sign test of 14.14 uses a shift
of one tenth. At integral addresses it picks left
at the center and right only strictly past it. -/
theorem sign_choice : attempt x = true ↔
    0 < 10*(x.addr.val-center s) - 1 := by
  simp only [attempt,decide_eq_true_eq]; omega

/-- A new germ offer comes from exactly one
direction, must be in the growth windows, and obeys
the reach, end and direction tests of 14.15. -/
theorem g_offer (j : Bool) :
    gOffer x r j = some .germ ↔
      x.kind = .germ ∧ j = attempt x ∧ gProposal x r j := by
  unfold gOffer
  split_ifs <;> simp_all

/-- An offer can create at most at distance G-size
from the center, never outside the five colonies. -/
theorem permitted_address (j : Bool) (o : gOffer x r j = some .germ) :
    ∃ i : Address s, i.val = x.addr.val+sign j ∧ |i.val-center s| ≤ x.size.val := by
  obtain ⟨_,_,_,_,l,m,_,d⟩ := (g_offer x r j).mp o
  have h := abs_lt.mp d
  change -(x.size.val:ℤ) < x.addr.val-center s ∧ x.addr.val-center s < x.size.val at h
  simp only [germEnd,Bool.false_eq_true,ite_false,ite_true] at l m
  refine ⟨⟨x.addr.val+sign j,?_⟩,rfl,?_⟩
  · rw [Set.mem_Ico]
    cases j <;> simp [sign] <;> omega
  · change |x.addr.val+sign j-center s| ≤ _
    rw [abs_le]
    cases j <;> simp [sign] <;> omega

end
end Gacs.Paper.Fourteen
