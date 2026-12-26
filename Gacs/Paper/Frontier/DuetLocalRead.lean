module

public import Gacs.Paper.Frontier.DuetSealGoal

/-! §§16.4 and 20.2. A call uses only two earlier neighbours.
Retain the read-to-write delay so the cone can shrink at every step. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15
namespace Doom

open Seventeen.Locus
variable {j}


theorem delayedRead (lt : a < t) (sw : switch j.h x t) (safe : guard j.M j.h x t true)
    (past : ∀ w ∈ Set.Ico a t, member j.A x w) :
    ∃ u, u < t ∧ t < u+j.s.high ∧ u + j.s.low/4 ≤ t ∧ j.h x u = j.h x (max a u) ∧
      Control.Follows (j.inputAt x u) (j.data x t) := by
  obtain ⟨z,stamp,step,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt lt) sw
  have old : (j.A.F (j.h x z)).kind = .member := by
    have h := past _ ⟨le_max_left a z,max_lt lt step.1⟩
    unfold Seventeen.member at h
    rw [throughout j.ground.regular.right step (le_max_right a z) (max_lt lt step.1)] at h
    exact h
  have active : (j.A.F (j.h x z)).kind.live := by rw [old];trivial
  obtain ⟨u,zu,lag,upper,eq,write⟩ := observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite stamp step (j.ground.letters _ active).1 safe
  have ut : u < t := (lt_add_of_pos_right _ (by
    have := j.M.P.pos; positivity : 0 < j.M.P.lower/4)).trans_le lag
  exact ⟨u,ut,upper,lag,eq.trans (throughout j.ground.regular.right step
    (zu.le.trans (le_max_right a u)) (max_lt lt ut)).symm,j.physical _ _ _ write⟩

theorem partnersAt (now : belonging j.A o x u)
    (all : ∀ side : Bool, belonging j.A o (Gap15.near j.A x side) u →
      shut (j.r.state (j.h (Gap15.near j.A x side) u))) : peers (j.inputAt x u) := by
  right
  intro r adj mat
  have eq := (j.nearby adj).2
  change Matched (j.data x u).core.val (((j.inputAt x u).side r).2.core.val) r at mat
  change late (((j.inputAt x u).side r).2.core.val)
  rw [eq] at mat ⊢
  have h := (Twelve.adjacent_origin x r (j.data x u).core.val.toHead
    (j.data (Ten.shift x r j.M.B) u).core.val.toHead).mpr mat.next
  unfold consistent at h
  rw [site_eq] at h
  exact (all r ⟨h.symm.trans now.1,mat.that.1⟩).1

theorem localContinue (start : belonging j.A o x a → shut (j.r.state (j.h x a))) (cold : coldRow j o a)
    (past : ∀ z, a ≤ z → z+j.s.low/4 ≤ t → ∀ y,
      y = x ∨ (∃ r, y = Gap15.near j.A x r) → belonging j.A o y z → shut (j.r.state (j.h y z)))
    (lt : a < t) (sw : switch j.h x t) (safe : guard j.M j.h x t true)
    (old : ∀ w ∈ Set.Ico a t, belonging j.A o x w)
    (after : (atCell j.A ⟨x,t⟩).kind.live) :
    belonging j.A o x t ∧ shut (j.r.state (j.h x t)) ∧
      (j.r.state (j.h x t)).addr.val ≠ center j.s := by
  obtain ⟨u,ut,upper,lag,eq,step⟩ := delayedRead (j:=j) lt sw safe (fun w h => (old w h).2)
  have prev := old _ ⟨le_max_left a u,max_lt lt ut⟩
  have before : belonging j.A o x u := by
    change Twelve.origin x (j.r.state (j.h x u)).toHead = o ∧
      (j.r.state (j.h x u)).kind = .member
    rw [eq]
    exact prev
  have pair : shut (j.r.state (j.h x u)) ∧ peers (j.inputAt x u) := by
    rcases le_total a u with au|ua
    · exact ⟨past u au lag x (.inl rfl) before,partnersAt before
      (fun r => past u au lag _ (.inr ⟨r,rfl⟩))⟩
    rw [max_eq_left ua] at eq prev
    refine ⟨?_,Or.inl ?_⟩
    · rw [eq];exact start prev
    change (j.r.state (j.h x u)).frozen.val = 0
    rw [eq]
    exact cold.1 x prev
  have stay : ¬Control.relief (j.inputAt x u) := by
    rcases le_total a u with au|ua
    · exact beforeSeal before (.inr (fun r => past u au lag _ (.inr ⟨r,rfl⟩)))
    exact beforeSeal before (.inl (cold.2 u ua (lt.trans upper)).1)
  have quiet : (j.r.state (j.h x u)).addr.val ≠ center j.s → ¬Control.cleared (j.inputAt x u) := by
    intro out
    rcases le_total a u with au|ua
    · exact beforeClearAt before (fun r own => (past u au lag _ (.inr ⟨r,rfl⟩) own).2.1) fun mid => (out mid).elim
    exact cold.unclear before ua (lt.trans upper)
  obtain ⟨outside,loc,m,stable⟩ := sealed_call step before.2 after pair.1 pair.2 stay quiet
  have same : (j.r.state (j.h x t)).addr = (j.r.state (j.h x u)).addr := loc
  refine ⟨⟨?_,m⟩,stable,?_⟩
  · change x - (j.r.state (j.h x t)).addr.val*j.s.B = o
    rw [same]
    exact before.1
  rw [same]
  exact outside

end Doom
end Stage
end
end Gacs.Paper.Frontier

