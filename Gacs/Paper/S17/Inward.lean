module

public import Gacs.Paper.S17.Replacement
public import Gacs.Paper.S17.Skim

/-! 17.2. The survival input in Crossing.steady uses an actual sibling, at the physical site that just lost its member, if a marked donor is to stop spending the 14.3 timer. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near viewed)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {a u v d t b : Time}
    {f : Gap15.Fields A} {j : Bool} {q : ℕ}

/-- A tested strip supplies the last read of each live actor, so the two legal
addresses used for the 13.6 classification do not have to be assumed. -/
theorem FrontTests.legal (r : FrontTests A x d t) (a : Ground A) (p : Gap15.Table A)
    (k : y = x ∨ ∃ i, y = near A x i) (l : d ≤ b) (e : b ≤ t)
    (h : (atCell A ⟨y,b⟩).kind.live) : Twelve.legal (atCell A ⟨y,b⟩).toHead := by
  have z : A.M.P.upper ≤ 3*A.M.P.upper := le_mul_of_one_le_left zero_le (by norm_num)
  have c : viewed A y b := fun _ m n =>
    r.test _ k _ (l.trans_lt (n.trans_le (add_le_add_right z _))) (m.trans e)
  obtain ⟨_,_,_,o⟩ := Gap15.recent_input a c h (z.trans (r.warm.trans l))
  exact p.place _ _ o h

/-- At a nonterminal member, failure of exposure implies a sibling at the actual
adjacent site, even when the physical neighborhood also has latent or invisible letters. -/
theorem heardSibling (m : member A y b) (k : ¬endCell j (A.F (A.h y b)).toHead)
    (h : ¬anyExposed (readAt f y b)) :
    siblings (atCell A ⟨y,b⟩) (atCell A ⟨near A y j,b⟩) j := by
  let i := Gap15.Fields.nearby (A:=A) y b
  have here : (repairCells (f.input i)).center = atCell A ⟨y,b⟩ := by
    change (f.repair i.center).toActor.toCell = _
    rw [f.actor]
    rfl
  have pair : paired (repairCells (f.input i)) j := by
    by_contra z
    exact h ⟨j,(member_exposed (repairCells (f.input i)) j (by rw [here]; exact m)).mpr
      ⟨z,by rw [here]; exact k⟩⟩
  have site : i.side j = A.h (near A y j) b := Gap15.contactSite (A:=A) pair.1
  have there : (repairCells (f.input i)).side j = atCell A ⟨near A y j,b⟩ := by
    change (f.repair (i.side j)).toActor.toCell = _
    rw [f.actor,site]
    rfl
  rw [←here,←there]
  exact pair.2

/-- On Young, a contact can fail to be a replacement member only through the
precise younger-at-zero branch of 13.6. The older nonmember case is excluded. -/
theorem at_contact (r : FrontTests A x d t) (a : Ground A) (p : Gap15.Table A)
    (l : d ≤ b) (e : b ≤ t) (z : young A x d t)
    (m : member A (near A x j) b) (k : ¬endCell (!j) (A.F (A.h (near A x j) b)).toHead)
    (u : siblings (atCell A ⟨near A x j,b⟩) (atCell A ⟨x,b⟩) (!j)) :
    member A x b ∨ cutPair (atCell A ⟨x,b⟩) (atCell A ⟨near A x j,b⟩) := by
  by_cases n : member A x b
  · exact .inl n
  have low := z b l e n u.2.1
  rcases u.2.2.1 with g|g
  · exact .inl (inside_peer (r.legal a p (Or.inr ⟨j,rfl⟩) l e u.1)
      (r.legal a p (Or.inl rfl) l e u.2.1) m k g u.2.1)
  rcases g.2 with ⟨_,_,y⟩|⟨_,y⟩
  · exact (low.ne y).elim
  exact .inr y

/-- The younger branch does not occur at all. Its nonmember would be nearer to the center than the member, and
only a germ can be. A germ is excluded by the validity of the cut. -/
theorem at_member (r : FrontTests A x d t) (a : Ground A) (p : Gap15.Table A)
    (l : d ≤ b) (e : b ≤ t) (z : young A x d t)
    (m : member A (near A x j) b) (k : ¬endCell (!j) (A.F (A.h (near A x j) b)).toHead)
    (u : siblings (atCell A ⟨near A x j,b⟩) (atCell A ⟨x,b⟩) (!j)) : member A x b := by
  by_contra n
  have low := z b l e n u.2.1
  rcases u.2.2.1 with g|g
  · exact n (inside_peer (r.legal a p (Or.inr ⟨j,rfl⟩) l e u.1)
      (r.legal a p (Or.inl rfl) l e u.2.1) m k g u.2.1)
  rcases g.crossing with ⟨_,_,y⟩|⟨closer,y⟩
  · exact low.ne y
  have far := r.legal a p (Or.inl rfl) l e u.2.1
  have home := r.legal a p (Or.inr ⟨j,rfl⟩) l e u.1
  have alive := u.2.1
  have mem : (atCell A ⟨near A x j,b⟩).kind = .member := m
  have no : (atCell A ⟨x,b⟩).kind ≠ .member := n
  have cut := g.second
  unfold Thirteen.ahead centerDist center at closer
  unfold Twelve.legal at far home
  rw [show (atCell A ⟨near A x j,b⟩).toHead.kind = .member from mem] at home
  change innerAddr s (atCell A ⟨near A x j,b⟩).addr.val at home
  unfold innerAddr at home
  rw [abs_eq_max_neg,abs_eq_max_neg] at closer
  cases kind : (atCell A ⟨x,b⟩).kind with
  | vac => exact alive.1 kind
  | latent => exact alive.2 kind
  | germ => exact cut ⟨kind,mem,y⟩
  | member => exact no kind
  | growth c =>
    rw [show (atCell A ⟨x,b⟩).toHead.kind = .growth c from kind] at far
    have side := far.2
    change arm s c (atCell A ⟨x,b⟩).addr.val at side
    cases c <;> simp only [arm,Bool.false_eq_true,ite_true,ite_false] at side <;> omega
  | channel c =>
    rw [show (atCell A ⟨x,b⟩).toHead.kind = .channel c from kind] at far
    have side := far.2.1
    change arm s c (atCell A ⟨x,b⟩).addr.val at side
    cases c <;> simp only [arm,Bool.false_eq_true,ite_true,ite_false] at side <;> omega

end
end Gacs.Paper.Seventeen
