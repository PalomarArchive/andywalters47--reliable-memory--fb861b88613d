module

public import Cont.Arms

/-! One step of the support chain. An arm in its shrink phase which goes on for 267 upper dwells had a partner of the same
raw origin on each inner side. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {a N n m c : ℕ} {t v : Time} {dir : Bool}

/-- An arm keeps its address, and its age does not fall. -/
theorem arm_keeps {w : Ten.Input (Control.S j.s)} {z : Control.D j.s} (call : Control.Follows w z)
    (old : w.center.2.kind.live) (live : z.kind.live) (out : z.kind ≠ .member) :
    w.center.2.repair.addr = z.repair.addr ∧ w.center.2.repair.age.val ≤ z.repair.age.val := by
  obtain ⟨_,_,addr,age⟩ := arm_motion call old live out
  refine ⟨addr,?_⟩
  rw [←age]
  unfold Control.movement Control.marchStep
  dsimp only
  split
  · rename_i h
    have := (plus_age h.2.2.1).1
    change (Control.cells w).center.age.val ≤ _
    omega
  · exact le_rfl

namespace Site
variable (S : Site j x a N)
include S

theorem keeps (mn : m ≤ n) (nN : n ≤ N) (all : ∀ i, m ≤ i → i ≤ n → arm j x (date a i)) :
    rawAt j x (date a m) = rawAt j x (date a n) ∧ ageOf j x (date a m) ≤ ageOf j x (date a n) := by
  induction n, mn using Nat.le_induction with
  | base => exact ⟨rfl,le_rfl⟩
  | succ n mn ih =>
    obtain ⟨e,l⟩ := ih (by omega) fun i x y => all i x (by omega)
    by_cases st : j.A.h x (date a (n+1)) = j.A.h x (date a n)
    · have e' : j.data x (date a (n+1)) = j.data x (date a n) := congrArg (fun z => (j.cell z).2) st
      unfold rawAt atCell at *
      unfold ageOf at *
      rw [st,e']
      exact ⟨e,l⟩
    have old := all n mn (by omega)
    have new := all (n+1) (by omega) le_rfl
    obtain ⟨u,r,same⟩ := S.follows nN st new.1
    have f := j.physical (atTime j.A.h u) x _ r.called
    have back : j.data x (date a n) = (j.readControl x u).center.2 := congrArg (fun z => (j.cell z).2) same.symm
    have k := arm_keeps f (by rw [←back]; exact old.1) new.1 new.2
    have k1 : (j.data x (date a n)).repair.addr = (j.data x (date a (n+1))).repair.addr := by rw [back]; exact k.1
    have k2 : ageOf j x (date a n) ≤ ageOf j x (date a (n+1)) := by unfold ageOf; rw [back]; exact k.2
    refine ⟨e.trans ?_,l.trans k2⟩
    change ((j.data x (date a n)).repair.addr:ℤ) = ((j.data x (date a (n+1))).repair.addr:ℤ)
    rw [k1]

/-- The checked run of an arm. -/
theorem checks (nN : n ≤ N) (all : ∀ i, m ≤ i → i ≤ n → arm j x (date a i)) :
    Fourteen.IntervalChecks j.A.M j.A.h x (date a m) (date a n) := by
  have g := j.ground
  refine ⟨g.tests,g.regular.right,g.regular.finite,fun b l h => ?_,fun b l h => ?_⟩
  · obtain ⟨i,q,e,_,s⟩ := grid_of (j := j) l h
    rw [s]
    exact (g.letters _ (all i q e).1).1
  · exact (S.tests x (.inl rfl) b ((date_le.mpr (Nat.zero_le _)).trans (l.trans le_self_add))
      (h.trans (date_le.mpr nN))).2

/-- **The support step.** -/
theorem partner (mn : m+266*highN j.s ≤ n) (nN : n ≤ N) (all : ∀ i, m ≤ i → i ≤ n → arm j x (date a i))
    (old : ∀ i, m ≤ i → i ≤ n → stopAt j.s < ageOf j x (date a i) ∧ ageOf j x (date a i) < j.s.U-1)
    (inner : ¬endCell dir (atCell j.A ⟨x,date a n⟩).toHead) :
    ∃ i, m ≤ i ∧ i ≤ n ∧ siblings (atCell j.A ⟨x,date a i⟩) (atCell j.A ⟨Gap15.near j.A x dir,date a i⟩) dir := by
  obtain ⟨t,lo,hi,no⟩ := (actualPurge j).interrupt (S.checks nN all) (by
    change date a m+266*((highN j.s:ℕ):Time) ≤ date a n
    unfold date
    exact_mod_cast (by omega : a+m+266*highN j.s ≤ a+n))
  obtain ⟨i,mi,iN,_,s⟩ := grid_of (j := j) lo hi
  have row : atTime j.A.h t = atTime j.A.h (date a i) := funext s
  refine ⟨i,mi,iN,?_⟩
  have on := all i mi iN
  have age := old i mi iN
  have addr := (S.keeps iN nN fun q x y => all q (by omega) y).1
  have st : atCell j.A ⟨x,t⟩ = atCell j.A ⟨x,date a i⟩ := by unfold atCell; rw [s]
  have st' : atCell j.A ⟨Gap15.near j.A x dir,t⟩ = atCell j.A ⟨Gap15.near j.A x dir,date a i⟩ := by unfold atCell; rw [s]
  have retr := S.fund.retrieved
  have inner' : ¬endCell dir (atCell j.A ⟨x,date a i⟩).toHead := by
    unfold endCell index at inner ⊢
    change ¬(rawAt j x (date a i))%_ = _
    rw [addr]; exact inner
  have bare : ¬protectedNow (neighborsAt j.A x t).center dir := by
    change ¬protectedNow (atCell j.A ⟨x,t⟩) dir
    rw [st]
    have a1 : stopAt j.s < (atCell j.A ⟨x,date a i⟩).age.val := age.1
    rintro (⟨h,_⟩|⟨_,h|h⟩|⟨_,_,h⟩|⟨_,_,h|h⟩)
    · exact on.2 h
    · exact (a1.trans_le h.2).not_ge retr
    · exact a1.not_ge h.2
    · exact inner' h
    · exact a1.not_gt h
    · refine inner' ?_
      have q := two_le j
      change ((atCell j.A ⟨x,date a i⟩).addr.val:ℤ)%(j.s.Q:ℤ) = endAddr j.s dir
      rw [h]
      unfold germEnd endAddr
      cases dir
      · simp
      · simp only [ite_true]
        rw [show 3*(j.s.Q:ℤ)-1 = ((j.s.Q:ℤ)-1)+(j.s.Q:ℤ)*2 by ring,Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (by omega) (by omega)]
  have cover : supportsAt (neighborsAt j.A x t) dir := by
    by_contra off
    refine no ⟨dir,⟨?_,off,bare⟩,.inr (.inl ?_)⟩
    · change (atCell j.A ⟨x,t⟩).kind.live
      rw [st]; exact on.1
    · change (atCell j.A ⟨x,t⟩).kind ≠ .member
      rw [st]; exact on.2
  have kin := (Locus.contact cover).1
  change siblings (atCell j.A ⟨x,t⟩) (atCell j.A ⟨Gap15.near j.A x dir,t⟩) dir at kin
  rwa [st,st'] at kin

end Site
end
end Gacs.Paper.SteadyBirth
