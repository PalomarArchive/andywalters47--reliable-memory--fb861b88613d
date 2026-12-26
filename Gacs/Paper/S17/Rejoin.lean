module

public import Gacs.Paper.S17.Inward

/-! 17.2 → Crossing.steady. An actual repayment by a parental loss or a precise new contact, with the latter requiring a replacement from the opposite side or a zero-age straddle. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a u v d t b : Time}
    {f : Gap15.Fields A} {j : Bool} {q : ℕ} {w : Purging A}

/-- The actual date that stopped an otherwise decisive run of the parent's
14.3 calls. The child site must have changed after its recorded loss. -/
structure Rejoined (A : Scene s S D) (x : ℤ) (j : Bool) (d b : Time) : Prop where
  later : d < b
  contact : siblings (atCell A ⟨near A x j,b⟩) (atCell A ⟨x,b⟩) (!j)
  origin : (∃ r i, d < r ∧ Restored A x (!j) r i b) ∨
    (¬member A x b ∧ cutPair (atCell A ⟨x,b⟩) (atCell A ⟨near A x j,b⟩))

namespace JoinedArm
variable (r : JoinedArm f x j u v d) (p : Protocol f)
include r p

/-- The donor could not have requested through its actual colony end. Its
displayed address still has that property at the time of a possible return. -/
theorem room (m : (atCell A ⟨x,v⟩).kind = .member)
    (h : MemberRun A (near A x j) d b) :
    ¬endCell (!j) (A.F (A.h (near A x j) b)).toHead := by
  have k := (r.grant.issued m p.heal).2.2.1
  have e : ¬endCell (!j) (f.repair (A.h (near A x j) u)).toHead :=
    fun y => k.2.1 (Or.inl ⟨k.1,y⟩)
  rw [f.actor] at e
  unfold endCell
  rw [(r.main.paste h).fixed p.table]
  exact e

/-- A lost child's continuing parent cannot stop its fast timer using a
replacement it supplied itself. The only alternative to the opposite donor is
the younger nonmember at a work-period cut. -/
theorem rejoin (positive : positiveArms f) (c : ClearClock f q) (fast : priorityKill f w)
    (age : v+2*A.M.P.upper ≤ d) (z : d ≤ v+(q:Time)*A.M.P.lower)
    (test : FrontTests A x d t) (no : young A x d t)
    (sw : switch A.h x d) (gone : ¬(A.F (A.h x d)).kind.live)
    (h : MemberRun A (near A x j) d t) (e : d+266*A.M.P.upper ≤ t) :
    ∃ b, b ≤ t ∧ Rejoined A x j d b := by
  obtain ⟨b,k,y,flags⟩ := r.release p c age z positive fast h e
  have u₀ : v < d := (lt_add_of_pos_right _ (mul_pos (by norm_num)
    (A.M.P.pos.trans_le A.M.P.ordered))).trans_le age
  have m := (r.fresh v le_rfl u₀).live v ⟨le_rfl,le_rfl⟩
  have room₀ := r.room p m (h.until k.1 k.2)
  have live := h.live _ k
  have a := heardSibling live room₀ y
  rw [show near A (near A x j) (!j) = x by cases j <;> simp [Gap15.near,Ten.shift]] at a
  have strict : d < b := lt_of_le_of_ne k.1 (fun eq => by
    subst b
    exact gone a.2.1)
  refine ⟨b,k.2,strict,a,?_⟩
  by_cases occ : member A x b
  · have n : ¬member A x d := fun u => gone (by rw [show (A.F (A.h x d)).kind = .member from u]; trivial)
    exact .inl (opposite_grant h.ground p test no sw n k.1 k.2 occ flags)
  exact .inr ⟨occ,(at_contact test h.ground p.table k.1 k.2 no live room₀ a).resolve_left occ⟩

/-- Within the allowed 300 dwells, a parent's first loss follows or an
actual replacement contact occurs. No persistence across a contact is assumed. -/
theorem repayment (positive : positiveArms f) (c : ClearClock f q) (fast : priorityKill f w)
    (age : v+2*A.M.P.upper ≤ d) (z : d ≤ v+(q:Time)*A.M.P.lower)
    (test : FrontTests A x d t) (no : young A x d t)
    (sw : switch A.h x d) (gone : ¬(A.F (A.h x d)).kind.live)
    (e : d+266*A.M.P.upper ≤ t) :
    (∃ b, d < b ∧ b ≤ d+266*A.M.P.upper ∧ switch A.h (near A x j) b ∧
      ¬member A (near A x j) b ∧ ∀ a, u ≤ a → a < b → member A (near A x j) a) ∨
    ∃ b, b ≤ d+266*A.M.P.upper ∧ Rejoined A x j d b := by
  have l : d ≤ d+266*A.M.P.upper := le_self_add
  by_cases o : ∀ a ∈ Set.Icc d (d+266*A.M.P.upper), member A (near A x j) a
  · have checks : FrontTests A x d (d+266*A.M.P.upper) :=
      ⟨test.warm,fun y n i u₀ i₀ => test.test y n i u₀ (i₀.trans e)⟩
    have run : MemberRun A (near A x j) d (d+266*A.M.P.upper) :=
      ⟨r.main.ground,l,o,fun t₀ k => (checks.test _ (Or.inr ⟨j,rfl⟩) _
        (k.1.trans_lt (lt_add_of_pos_right _ (mul_pos (by norm_num)
          (A.M.P.pos.trans_le A.M.P.ordered)))) k.2).2⟩
    exact .inr (r.rejoin p positive c fast age z checks (fun v l k => no v l (k.trans e)) sw gone run le_rfl)
  push Not at o
  obtain ⟨i,ik,absent⟩ := o
  obtain ⟨b,a₀,k,g,off,old⟩ := firstExit r.main.ground.regular.right r.main.ground.regular.finite
    (x:=near A x j) (P:=fun z => (A.F z).kind = .member) ik.1
    (r.main.live d ⟨r.main.first,le_rfl⟩) absent
  left
  refine ⟨b,a₀,k.trans ik.2,g,off,?_⟩
  intro a₁ au ab
  rcases le_total a₁ d with m|m
  · exact r.main.live _ ⟨au,m⟩
  exact old _ m ab

end JoinedArm

end
end Gacs.Paper.Seventeen
