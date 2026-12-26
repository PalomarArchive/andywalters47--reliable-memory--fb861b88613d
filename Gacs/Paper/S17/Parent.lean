module

public import Gacs.Paper.S17.Interval

/-! Lemma 14.18 → §§15.12, 15.16–17 and 17.2. The Member
animation identifies a sibling at the physical instant of the
child's switch, for each qualifying donor even if a choice of
parent has yet to be made. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene atCell Ground)
variable {s : Level} {S D : Type} {A : Scene s S D} {j : Bool}
    {y x : ℤ} {u t : Time} {k : S → Bool}

/-- Two earlier upper periods with a missing visible peer
and a nonterminal member suffice to set the required mark. -/
theorem mark_at_read (p : MemberUpdates A k)
    (r : IntervalChecks A.M A.h y u t)
    (q : u+2*A.M.P.upper ≤ t) (live : (A.F (A.h y t)).kind.live)
    (old : ∀ i, u ≤ i → i < t → (A.F (A.h y i)).kind = .member ∧
      ¬endCell j (A.F (A.h y i)).toHead ∧
      ¬seenLetter A.M.L (A.h (Ten.shift y j A.M.B) i)) :
    (A.F (A.h y t)).frozen.val ≠ 0 := by
  have g : u+A.M.P.upper ≤ t := (add_le_add_right
    (show A.M.P.upper ≤ 2*A.M.P.upper by rw [two_mul]; exact le_self_add) _).trans q
  have b : up A.M A.h y t := fun i m d => r.occupied i (le_of_add_le_add_right (g.trans d)) m
  have o : observed A.M A.h y t := fun i m d =>
    r.checks i (le_of_add_le_add_right (g.trans d.le)) m
  obtain ⟨i,l,e,w⟩ := last_read r.passed r.regular r.finite b o (le_add_self.trans g)
  have h : i < t := (lt_add_of_pos_right _ (by have := A.M.P.pos; positivity :
    0 < A.M.P.lower/4)).trans_le l
  obtain ⟨m,z,c⟩ := old i (lt_of_add_lt_add_right (q.trans_lt e)).le h
  exact (marked_donor p w m live z c).1

/-- A member animation whose donor has a legal member address
cannot have come from the outward colony endpoint. -/
theorem donor_interior {z v : Cell s} (e : innerAddr s z.addr.val)
    (f : innerAddr s v.addr.val) (a : v.addr.val = z.addr.val + sign j) :
    ¬endCell (!j) v.toHead := by
  unfold endCell index
  rw [Int.emod_eq_of_lt f.1 f.2]
  cases j <;> simp [endAddr,sign] at a ⊢ <;> unfold innerAddr at e <;> omega

/-- The actual donor and child are siblings at the installation
date. The requirements are local transition projections, continuous
donor life, tested switches, hidden target before the switch, and
a frozen donor at the old read. -/
theorem together (a : Ground A) (p : MemberUpdates A k) (l : u ≤ t)
    (h : Fourteen.explains (view A.M.L A.F A.M.B (atTime A.h u) x)
      (atCell A ⟨x,t⟩) (A.call (view A.M.L A.F A.M.B (atTime A.h u) x)) j)
    (m : (atCell A ⟨x,t⟩).kind = .member)
    (c : innerAddr s (atCell A ⟨x,t⟩).addr.val)
    (d : (A.F (A.h (Ten.shift x j A.M.B) u)).kind = .member)
    (e : innerAddr s (A.F (A.h (Ten.shift x j A.M.B) u)).addr.val)
    (z : (A.F (A.h (Ten.shift x j A.M.B) u)).frozen.val ≠ 0)
    (r : InFlight A (Ten.shift x j A.M.B) (!j) u t) :
    siblings (atCell A ⟨x,t⟩) (atCell A ⟨Ten.shift x j A.M.B,t⟩) j := by
  obtain ⟨_,v,w,_,_,adj,_⟩ := explained _ _ _ _ h
  have e₀ := h.2.2.1
  have loc := (location A.M.L A.F adj).2.2
  rw [loc] at e₀ v w
  have i := donor_interior c e e₀
  obtain ⟨q,b,f,g⟩ := retained_donor a r p d i z l
  let o := atCell A ⟨x,t⟩
  let y := atCell A ⟨Ten.shift x j A.M.B,t⟩
  have addr : y.addr.val = o.addr.val + sign j := by unfold y atCell; rw [b]; exact e₀
  have k₀ : y.kind = .member := q.trans d
  have t₀ : o.age = y.age := v.trans g.symm
  have w₀ : o.color = y.color := w.trans f.symm
  change siblings o y j
  have m₀ : o.kind = .member := m
  exact ⟨by simp [m₀,Kind.live],by simp [k₀,Kind.live],
    Or.inl ⟨age_link o y j t₀ addr,addr,by simp [m₀,k₀],
      by simp [growthLink,k₀],by simp [growthLink,m₀]⟩,w₀,by simp [gAgree,m₀]⟩

end
end Gacs.Paper.Seventeen
