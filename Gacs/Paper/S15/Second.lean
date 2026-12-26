module

public import Gacs.Paper.S15.Middle

/-! Projection of one update on the middle
member and another passive read one body left.
Discharge the stored depth, wish, creating and
dying tests and the two independent delay phases. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable (s : Level)

def afterMiddle : Repair s :=
  let u := middleRead s
  let r := control u (loaded p₂)
  { u.center with
    depth := watchAfter s u
    creating := (create (repairActors u)).creating
    dying := observeDeath (repairActors u)
    wish := endHeal u u.center.wish
    healing := r.1
    decaying := r.2.1 }

def secondRead := offeredRight s (awake s 1 0 .latent) (afterMiddle s)

/-- At the newly healed member, the exposed
left edge advertises a member and the observed
sibling gives depth three. The request remains
on. The delayed Control-decay, Purge and March
cannot act yet from fresh timers, and Heal-sync
sees equal ages. -/
theorem middle_update :
    let u := middleRead s
    let x := afterMiddle s
    (x.depth true).val = 3 ∧ x.wish false = .member ∧ x.creating false = true ∧
    x.dying.self = false ∧ x.dying.side true = false ∧
    x.healing.val = 1 ∧ x.decaying = false ∧
    next (fresh p₁) = some ⟨false,(waitStep true (loaded p₁)).2⟩ ∧
    (dieAction u.center.toCell (fresh p₁)).1 = u.center.toCell ∧
    (march (repairCells u) (loaded p₁)).1 = u.center.toCell ∧
    healSync (repairCells u) u.center.depth = u.center.toCell := by
  let u := middleRead s
  have g := after_first s
  have h : anyExposed u := ⟨false,g.2.2⟩
  have k := slow_decay u (loaded p₂) h
  have b : endGuard u false := by
    refine ⟨g.2.2,?_,?_,rfl⟩
    all_goals
      have p := (stages s).1
      have t : u.center.addr.val = 2 := Int.emod_eq_of_lt (by omega) (by omega)
      have q : 2 < s.U := by have := stages s; omega
      unfold edgeDistance
      rw [t,Int.emod_eq_of_lt (by omega) (by omega)]
      norm_num [endAddr,healSpan,delta]
  refine ⟨?_,?_,rfl,rfl,?_,?_,?_,rfl,rfl,rfl,equal_ages _ _ (fun j => by cases j <;> rfl)⟩
  · change (watchAfter s (middleRead s) true).val = 3
    simp only [watchAfter,watch,g.1,g.2.1]
    rfl
  · exact (advertises u false u.center.wish (by simp [endOffer,b])).2.1
  · change (observeDeath (repairActors u)).side true = false
    simp only [observeDeath,watchDying]
    split <;> rfl
  · exact congrArg Fin.val k.1
  · apply Bool.eq_false_iff.mpr
    exact fun t => (k.2.1.mp t).elim (fun f => Bool.noConfusion f)
      (fun e => (by decide : (loaded p₂).val ≠ 1) e)

/-- The next latent recipient, one body
to the left, can use that very donor and raise
Healing to two. Its own due phase has no
dependence on the middle donor's timer. -/
theorem second_animation :
    healAction (secondRead s) true (continuous p₁ 131) = .animate ∧
    (receiveNumber (secondRead s) true (continuous p₁ 131)).val = 2 := by
  obtain ⟨d,w,c,f,t,r,x,_⟩ := middle_update s
  let u := secondRead s
  have p := (stages s).1
  have e : (u.side true).addr.val = 2 := Int.emod_eq_of_lt (by omega) (by omega)
  have v : ¬endCell false (u.side true).toHead := by
    unfold endCell index
    rw [e,Int.emod_eq_of_lt (by omega) (by omega)]
    simp [endAddr]
  have b : (u.side true).kind = .member := rfl
  have h : acceptHeal u true := by
    refine ⟨?_,⟨?_,?_⟩,x,b,fun z => Bool.noConfusion z.1,?_,?_,?_,t,Or.inl rfl⟩
    · exact lt_of_eq_of_lt r (by decide)
    · simp [b,Kind.live]
    · simp [b,legitimate,v,Kind.extension]
    · simp [towards,e,center]; omega
    · change stronger true ((afterMiddle s).wish false) .latent
      rw [w]
      simp [stronger,Kind.strength]
    · exact lt_of_lt_of_eq (by decide : 1 < 3) d.symm
  rw [ready_phase]
  have g : healAction u true readyHeal = .animate :=
    (heal_animates ..).mpr ⟨rfl,rfl,h,⟨f,c⟩,rfl⟩
  exact ⟨g,((healed_from _ _ g).2.2.1).symm.trans (congrArg Nat.succ r)⟩

end
end Gacs.Paper.Fifteen
