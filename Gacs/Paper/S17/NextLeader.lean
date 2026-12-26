module

public import Gacs.Paper.S17.LeadingRead
public import Gacs.Paper.S17.Across

/-! G → §16.1. A protective neighbor of an old precursor is itself old, or a new member exactly across the age cut. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

variable {j : Bool} {r w : Cell s}

/-- Within a body, a member cannot be the same-period peer
of an old nonmember. A cross-period member has age zero. -/
theorem Mature.next (active : Mature r m)
    (legal : Twelve.legal r.toHead) (legal' : Twelve.legal w.toHead)
    (cost : m ≤ lossJ s) (funds : funded s)
    (edge : ¬endCell j r.toHead) (kin : siblings r w j)
    (reset : cutPair w r → w.kind = .member) :
    index w.toHead = index r.toHead+sign j ∧
    (Mature w (m+1) ∨ (w.kind = .member ∧ cutPair w r)) := by
  have eq := (same_colony kin).mpr edge
  refine ⟨eq,?_⟩
  by_cases k : w.kind = .member
  · right
    refine ⟨k,?_⟩
    have inv := swap _ _ _ kin
    rcases inv.2.2.1 with same|cut
    · have ne : ¬endCell (!j) w.toHead := (same_colony inv).mp (by rw [reverse_sign]; omega)
      exact False.elim (active.former (inside_peer legal' legal k ne same inv.2.1))
    rcases cut.crossing with ⟨_,c⟩|⟨_,c⟩
    · exact c
    have old := active.age
    have p := funds.cover
    have clash := c.1
    omega
  left
  have peer := (ancient_peer legal legal' (.inr active.age) edge kin reset).2
  exact ⟨kin.2.1,k,peer.resolve_left k⟩

/-- The tether is a true sibling read on the geometric neighbor.
Masked or missing ports cannot witness this contact. -/
theorem contact (kin : supportsAt (neighborsAt A x t) j) :
    siblings (atCell A ⟨x,t⟩) (atCell A ⟨Gap15.near A x j,t⟩) j ∧
    (cutPair (atCell A ⟨Gap15.near A x j,t⟩) (atCell A ⟨x,t⟩) →
      (atCell A ⟨Gap15.near A x j,t⟩).kind = .member) := by
  obtain ⟨⟨on,h⟩,ok⟩ := kin
  change (view A.M.L A.F A.M.B (atTime A.h t) x).adjacent j at on
  have e := (location A.M.L A.F on).2.2
  simp only [neighborsAt,basis,e] at h ok
  exact ⟨h,ok⟩

/-- One real lateral step from old nonmember stock in either
orientation. No pivot is postulated at a synthetic mesh point. -/
theorem Column.emerged (c : Column A x a t)
    (law : Table A) (orders : germOrders A) (purge : Purging A)
    (span : t ≤ a+reachSpan s) (stock : Mature (atCell A ⟨x,t⟩) m)
    (limit : m+401 ≤ lossJ s) (side : ¬endCell j (atCell A ⟨x,t⟩).toHead)
    (past : a+A.M.P.upper < u) (q : u+266*s.high = t)
    (seen : ∀ v ∈ Set.Icc u t, viewed A x v) :
    ∃ v ∈ Set.Icc u t, supportsAt (neighborsAt A x v) j ∧
      Mature (atCell A ⟨x,v⟩) (m+401) ∧
      index (atCell A ⟨x,v⟩).toHead = index (atCell A ⟨x,t⟩).toHead ∧
      (cutPair (atCell A ⟨Gap15.near A x j,v⟩) (atCell A ⟨x,v⟩) ∧
        (atCell A ⟨Gap15.near A x j,v⟩).kind = .member ∧
        index (atCell A ⟨Gap15.near A x j,v⟩).toHead =
          index (atCell A ⟨x,t⟩).toHead+sign j ∨
      Mature (atCell A ⟨Gap15.near A x j,v⟩) (m+402) ∧
        index (atCell A ⟨Gap15.near A x j,v⟩).toHead =
          index (atCell A ⟨x,t⟩).toHead+sign j) := by
  obtain ⟨v,bounds,old,idx,act⟩ := c.must_read law orders purge span stock limit side past q seen
  obtain ⟨linked,reset⟩ := contact act
  have late := past.trans_le bounds.1
  have left := c.legal law late old.live (seen v bounds)
  have obs := c.other j v ⟨le_self_add.trans late.le,bounds.2⟩
  obtain ⟨_,_,_,written⟩ := recent_input c.ground obs linked.2.1 (le_add_self.trans late.le)
  have right := law.place _ _ written linked.2.1
  have here : ¬endCell j (atCell A ⟨x,v⟩).toHead := by
    unfold endCell at side ⊢
    rwa [idx]
  obtain ⟨step,role⟩ := old.next left right limit law.budget here linked reset
  rw [idx] at step
  refine ⟨v,bounds,act,old,idx,?_⟩
  rcases role with r|r
  · exact Or.inr ⟨r,step⟩
  exact Or.inl ⟨r.2,r.1,step⟩

end
end Gacs.Paper.Seventeen.Locus
