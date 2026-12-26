module

public import Gacs.Paper.Gap15.Approval

/-! G → 14.18. Derive the donor's mark from the paid passive timer and its actual issued wish instead of assuming a stationary pair. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
  {x : ℤ} {j : Bool} {u t a : Time}

/-- Table projections used on both sides of a recovery.
All are constraints on the same scene, death and passive clocks. -/
structure Protocol (p : Fields A) where
  table : Table A
  kill : DieTable A
  wait : Dormant A p₁
  heal : HealCalls p wait
  signal : S → Bool
  renew : Seventeen.MemberUpdates A signal
  ratio : A.M.P.upper ≤ 2*A.M.P.lower

/-- Donor switch tests, both for the last determining read
and for subsequent changes up to and including installation. -/
structure Checked (A : Scene s S D) (x : ℤ) (u t : Time) : Prop where
  prior : viewed A x u
  after : ∀ b, u < b → b ≤ t → switch A.h x b → Fourteen.guard A.M A.h x b true

/-- The port looking back from the donor is precisely the
physical site of the latent recipient in either orientation. -/
theorem back_site (A : Scene s S D) (x : ℤ) (j : Bool) :
    Ten.shift (near A x j) (!j) A.M.B = x := by
  cases j <;> simp [near,Ten.shift]

namespace Protocol
variable (p₀ : Protocol p)
include p₀

/-- A member wish on the donor was issued on an actual
nonterminal member read. The supplied interval of invisibility
covers that read. This already forces a nonzero
Frozen field, even when the donor itself is very recent. -/
theorem marked_from_dim (e : Ingress A x u t j) (m : (atCell A ⟨x,t⟩).kind = .member)
    (ground : Ground A) (early : 2*A.M.P.upper ≤ u)
    (dim : ∀ i, u < i+2*A.M.P.upper → i < t → ¬seenLetter A.M.L (A.h x i))
    (r : Checked A (near A x j) u t) (l : u ≤ t) :
    (A.F (A.h (near A x j) u)).frozen.val ≠ 0 ∧
    innerAddr s (A.F (A.h (near A x j) u)).addr.val ∧ Window A (near A x j) (!j) u t := by
  obtain ⟨_,_,g,w,_⟩ := e.issued m p₀.heal
  have member : (A.F (A.h (near A x j) u)).kind = .member := by
    rw [← p.actor]
    exact g.1
  have alive : (A.F (A.h (near A x j) u)).kind.live := by simp [member,Kind.live]
  have past : A.M.P.upper ≤ u := by
    rw [two_mul] at early
    exact le_add_self.trans early
  obtain ⟨i,iu,limit,h⟩ := recent_input ground r.prior alive past
  have b := p₀.heal.write _ _ _ h member w
  have y := b.2.1
  have c := b.2.2.1
  change (p.repair (A.h (near A x j) i)).kind = .member at y
  change ¬legitimate (p.repair (A.h (near A x j) i)).toCell (!(!(!j))) at c
  rw [Bool.not_not] at c
  have head : (A.F (A.h (near A x j) i)).kind = .member := by rw [←p.actor]; exact y
  have term : ¬endCell (!j) (A.F (A.h (near A x j) i)).toHead := by
    rw [←p.actor]
    exact fun v => c (Or.inl ⟨y,v⟩)
  have before : ¬seenLetter A.M.L (A.h (Ten.shift (near A x j) (!j) A.M.B) i) := by
    rw [back_site]
    exact dim i limit (iu.trans_le l)
  have mark := (Seventeen.marked_donor p₀.renew (w := atTime A.h i) (x := near A x j)
    h head alive term before).1
  have addr := (inner_iff (near A x j) _).mp
    ((placed _ _ (p₀.table.place _ _ h alive)).1 member)
  refine ⟨mark,addr,r.after,?_⟩
  intro i k b₀
  rw [back_site]
  exact dim i (k.trans_le (by rw [two_mul]; gcongr; exact le_self_add)) b₀

/-- A member wish on the donor was issued on an actual
nonterminal member read. The recipient was hidden at that
read by its own paid delay. This already forces a nonzero
Frozen field, even when the donor itself is very recent. -/
theorem marked (e : Ingress A x u t j) (m : (atCell A ⟨x,t⟩).kind = .member)
    (q : Vacated p₀.wait x a u) (r : Checked A (near A x j) u t) (l : u ≤ t) :
    (A.F (A.h (near A x j) u)).frozen.val ≠ 0 ∧
    innerAddr s (A.F (A.h (near A x j) u)).addr.val ∧ Window A (near A x j) (!j) u t := by
  obtain ⟨z,f,_,_,_⟩ := e.issued m p₀.heal
  obtain ⟨early,dim⟩ := q.cover z f e.2.2.2 p₀.ratio
  exact p₀.marked_from_dim e m q.ground (le_add_self.trans early) dim r l

end Protocol

end
end Gacs.Paper.Gap15
