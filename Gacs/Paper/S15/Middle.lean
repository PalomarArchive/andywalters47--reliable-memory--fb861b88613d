module

public import Gacs.Paper.S15.Recipient

/-! One intervening observation of the
newly healed cell in the check of p.149. Use
a hidden left port (C10.10). On the right
the older member is already its sibling. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable (s : Level)

def firstDonor := healedMember s 3 2 0 .member
def firstRead := offeredRight s (awake s 2 0 .latent) (firstDonor s)
def restored := healedMember s 2 1 1 .latent
def middleRead := offeredRight s (restored s) (firstDonor s)

def watchAfter (u : Ten.Input (Repair s)) (j : Bool) :=
  watch (paired (repairCells u) j ∧ ¬endCell j u.center.toHead) ((u.side j).depth j)

/-- A member at address three can animate
the latent site immediately left of it. This
writes the indicated child fields, including
its first Healing count. The left Creating
bit survives and the initial measured depth
on the right is one. -/
theorem first_animation :
    let u := firstRead s
    healAction u true readyHeal = .animate ∧
    animate u.center.toCell (u.side true).toCell .member (edgeAddr s 2) =
      (restored s).toCell ∧
    receiveNumber u true readyHeal = (restored s).healing ∧
    (create (repairActors u)).creating false = true ∧
    watchAfter s u true = (restored s).depth true := by
  have e := available s (i := 3) (n := 2) (d := 2) (h := 0) (w := .member)
    (by decide) (by decide) (by decide) (by decide) (Or.inr rfl)
  have k : ¬paired (repairCells (firstRead s)) true := fun b => b.2.1.2 rfl
  refine ⟨e.1,rfl,Fin.ext e.2,rfl,?_⟩
  simp only [watchAfter,watch,k,false_and,ite_false]
  rfl

/-- On the next read the new site has a
sibling on the right in its own colony and
an exposed left side. -/
theorem after_first :
    let u := middleRead s
    paired (repairCells u) true ∧ ¬endCell true u.center.toHead ∧
    exposed (repairCells u) false := by
  let u := middleRead s
  have p := (stages s).1
  have a : u.center.addr.val = 2 := Int.emod_eq_of_lt (by omega) (by omega)
  have b : (u.side true).addr.val = 3 := Int.emod_eq_of_lt (by omega) (by omega)
  have c : (u.side true).addr.val = u.center.addr.val + sign true := by rw [a,b]; decide
  have d : ∀ j, ¬endCell j u.center.toHead := by
    intro j
    unfold endCell index
    rw [a,Int.emod_eq_of_lt (by omega) (by omega)]
    cases j <;> simp [endAddr]; omega
  have t : u.center.kind = .member := rfl
  have x : (u.side true).kind = .member := rfl
  have z : (u.side false).kind = .vac := rfl
  have l : u.center.kind.live := by simp [t,Kind.live]
  have r : (u.side true).kind.live := by simp [x,Kind.live]
  refine ⟨⟨rfl,l,r,Or.inl ⟨age_link _ _ true rfl c,c,?_,?_,?_⟩,rfl,?_⟩,d _,
    l,fun v => v.2.2.1.1 z,?_⟩
  · change u.center.kind = .germ ↔ (u.side true).kind = .germ
    simp [t,x]
  · exact ⟨fun _ g => Kind.noConfusion (x.symm.trans g),fun b => (member_off_arm b).elim⟩
  · exact ⟨fun _ g => Kind.noConfusion (t.symm.trans g),fun b => (member_off_arm b).elim⟩
  · exact fun g => False.elim (Kind.noConfusion (t.symm.trans g))
  change ¬ legitimate u.center.toCell false
  simp [legitimate,t,d,Kind.extension]

end
end Gacs.Paper.Fifteen
