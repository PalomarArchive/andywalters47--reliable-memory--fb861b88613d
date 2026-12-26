module

public import Gacs.Paper.S14.Delayed

/-! Boundary adjustment recorded on #4062, #4099
and #4102, for 14.7–8. At the first outer cell only,
check the actual backward sibling by 13.6 through
the boundary. Do not change the Depth counters. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)

variable {s : Level} (u : Input (Actor s)) (j g : Bool)

def firstOuter (x : Actor s) (j : Bool) :=
  x.kind.extension j ∧ x.addr.val = endAddr s j + sign j

def armSupport :=
  interior u (!j) ∨ (firstOuter u.center j ∧ paired (basis u) (!j))

def channelLimit (x : Actor s) (j : Bool) :=
  x.addr.val = (if j then 2*(s.Q:ℤ)-2 else -(s.Q:ℤ)+1)

def canOffer :=
  armSupport u j ∧
    ((u.center.kind.extension j ∧ ¬endCell j u.center.toHead ∧ u.center.kind = ext g j) ∨
      (u.center.addr.val = endAddr s j ∧ u.center.kind = .member)) ∧
    (g = false → ¬channelLimit u.center j)

def offer : Option Kind :=
  if active u j g then
    if canOffer u j g then some (ext g j)
    else if u.center.kind ≠ .germ then some .latent else none
  else none

/-- Apart from the first outer cell and the
explicit channel limit this is the printed offer on a matching extension. -/
theorem unchanged_offer (matchArm : u.center.kind.extension j → u.center.kind = ext g j)
    (f : ¬firstOuter u.center j)
    (c : g = false → ¬channelLimit u.center j) : offer u j g = propose u j g := by
  by_cases live : u.center.kind.extension j
  · have h := matchArm live
    simp [offer,canOffer,armSupport,advancing,propose,activeOffer,f,iff_true_intro c,and_iff_left h]
  simp [offer,canOffer,armSupport,advancing,propose,activeOffer,f,iff_true_intro c,live]

/-- A claimed extension is exactly an active call
with the support, head and address tests satisfied. -/
theorem offer_spec :
    offer u j g = some (ext g j) ↔ active u j g ∧ canOffer u j g := by
  have f : Kind.latent ≠ ext g j := by cases g <;> simp [ext]
  unfold offer
  split_ifs <;> simp_all

/-- A correctly backed first extension can
supply the next matching offer in either direction. -/
theorem across_offer (f : firstOuter u.center j) (matchArm : u.center.kind = ext g j)
    (b : paired (basis u) (!j)) (k : active u j g) :
    offer u j g = some (ext g j) := by
  have d := f.2
  have e := new_boundary j _ d
  have q := (stages s).1
  refine (offer_spec u j g).mpr
    ⟨k,Or.inr ⟨f,b⟩,Or.inl ⟨f.1,?_,matchArm⟩,?_⟩
  · intro t
    cases j <;> simp [endCell,endAddr] at e t <;> omega
  · intro _ t
    cases j <;> simp [endAddr,sign,channelLimit] at d t <;> omega

def armLess :=
  stronger j (intended u j) u.center.kind ∧
    (1 < ((u.side j).depth j).val ∨ firstOuter (u.side j) (!j)) ∧
    (u.side j).dying.side j = false ∧
    ((u.side (!j)).kind = .vac ∨ stronger j (intended u j) (intended u (!j)))

/-- Every unmodified bid is still subject to the same strength
and dying tests. Only the depth check can use the exception. -/
theorem nonGermLess.arm {u : Input (Actor s)} {j : Bool} (h : nonGermLess u j) :
    armLess u j := ⟨h.1,.inl h.2.1,h.2.2⟩

/-- Even with a relay over the first modular boundary, two
opposite live donors cannot both be selected. -/
theorem unique_arm (l : (u.side false).kind ≠ .vac)
    (r : (u.side true).kind ≠ .vac) : ¬(armLess u false ∧ armLess u true) := by
  rintro ⟨a,b⟩
  have f := a.2.2.2.resolve_left r
  have h := b.2.2.2.resolve_left l
  simp [stronger] at f h
  rcases h with k|k
  · omega
  · rw [k] at f; omega

/-- The matching receiver test differs from (14.1)
only at that single address on the indicated arm.
As in 14.8 the Ext proposal must separately be read. -/
theorem unchanged_test (k : ¬firstOuter (u.side j) (!j)) :
    armLess u j ↔ nonGermLess u j := by simp [armLess,nonGermLess,k]

/-- If the offer is the update seen in the
neighbor and Watch-dying used that same view, the
exception still certifies a non-dying backing sibling,
including at the intervening colony boundary.
A stale proposal is not covered by this inference. -/
theorem backing (v : Input (Actor s))
    (o : offer u j g = some ((v.side (!j)).wish j))
    (k : (v.side (!j)).wish j = ext g j)
    (m : (v.side (!j)).dying.side (!j) = (observeDeath u).side (!j))
    (a : armLess v (!j)) :
    paired (basis u) (!j) ∧ (u.side (!j)).dying.self = false := by
  rw [k] at o
  have l := ((offer_spec _ _ _).mp o).2.1
  have b : paired (basis u) (!j) := l.elim And.left And.right
  have n : (u.side (!j)).kind ≠ .vac := b.2.2.1.1
  have d := m.symm.trans a.2.2.1
  exact ⟨b,by simpa [observeDeath,watchDying,n] using d⟩

end
end Gacs.Paper.Fourteen
