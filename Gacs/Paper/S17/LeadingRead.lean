module

public import Gacs.Paper.S17.OlderLetters
public import Gacs.Paper.S17.ControlPort

/-! G → 16.1. At a displaced old nonmember still alive, bound the real two-phase Purge clock and recover an actual neighboring read in either orientation. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

variable {j : Bool}

/-- On the interior side of the physical pitch, neither the
expansion window nor any end-cell exemption can shelter this
older predecessor from the actual Purge test. -/
theorem Mature.unprotected {c : Cell s} (z : Mature c m)
    (funds : funded s) (limit : m ≤ lossJ s) (p : ¬endCell j c.toHead) :
    ¬protectedNow c j := by
  have old := z.age
  have cutoff := funds.cover
  have comp := funds.retrieved
  rintro (r|⟨_,g⟩|⟨_,_,d⟩|⟨_,_,r⟩)
  · exact p r.2
  · rcases g with ⟨_,e⟩|⟨_,e⟩ <;> omega
  · exact p d
  exact r.elim (fun _ => by omega) (fun h => p (germ_end h))

/-- The same nonmember, still near the old side of Finish,
was present at every read in the preceding 266 upper periods. -/
theorem Column.previous_stock (c : Column A x a t)
    (law : Table A) (orders : germOrders A) (span : t ≤ a+reachSpan s)
    (stock : Mature (atCell A ⟨x,t⟩) m) (limit : m ≤ lossJ s)
    (past : a+A.M.P.upper < u) (l : u ≤ t) (q : t ≤ u+266*s.high)
    (seen : viewed A x u) :
    Mature (atCell A ⟨x,u⟩) (m+401) ∧
    index (atCell A ⟨x,u⟩).toHead = index (atCell A ⟨x,t⟩).toHead := by
  have stays := c.old_unbroken law orders span stock limit
  have idx := c.preserved law stays past l le_rfl
    (show presentResidue A x t (index (atCell A ⟨x,t⟩).toHead) from ⟨stock.live,rfl⟩)
  obtain ⟨h⟩ := c.lifetime (z':=⟨x,t⟩) l
    (fun v k => c.old_live stays (past.trans_le k.1) k.2 law stock.live)
      past le_rfl seen span
  have prev := h.older_role law stock
  have count := h.calls q
  refine ⟨⟨prev.live,prev.former,?_⟩,idx.2⟩
  exact prev.age.trans (Nat.add_le_add_left (Nat.add_le_add_left count m) _)

/-- There is an actual time in the preceding 266 upper periods
with the required physical neighbor. Otherwise the old nonmember
has exhausted its death timer. -/
theorem Column.must_read (c : Column A x a t)
    (law : Table A) (orders : germOrders A) (purge : Purging A)
    (span : t ≤ a+reachSpan s) (stock : Mature (atCell A ⟨x,t⟩) m)
    (limit : m+401 ≤ lossJ s) (side : ¬endCell j (atCell A ⟨x,t⟩).toHead)
    (past : a+A.M.P.upper < u) (q : u+266*s.high = t)
    (seen : ∀ v ∈ Set.Icc u t, viewed A x v) :
    ∃ v ∈ Set.Icc u t, Mature (atCell A ⟨x,v⟩) (m+401) ∧
      index (atCell A ⟨x,v⟩).toHead = index (atCell A ⟨x,t⟩).toHead ∧
      supportsAt (neighborsAt A x v) j := by
  have prev (v : Time) (k : v ∈ Set.Icc u t) :=
    c.previous_stock law orders span stock (by omega) (past.trans_le k.1) k.2
      (q.ge.trans (add_le_add_left k.1 _)) (seen v k)
  have good : IntervalChecks A.M A.h x u t := by
    refine ⟨c.ground.tests,c.ground.regular.right,c.ground.regular.finite,
      fun v l h => (c.ground.letters _ (prev v ⟨l,h⟩).1.live).1,fun v l h => ?_⟩
    exact (seen v ⟨l,h⟩ v le_rfl (lt_add_of_pos_right _ (by
      rw [c.high]; exact (limits s).2.2.1.trans_le (limits s).2.2.2.1))).2
  obtain ⟨v,l,r,off⟩ := purge.interrupt good (by rw [c.high,q])
  obtain ⟨age,same⟩ := prev v ⟨l,r⟩
  have no : ¬endCell j (atCell A ⟨x,v⟩).toHead := by
    unfold endCell at side ⊢
    rwa [same]
  refine ⟨v,⟨l,r⟩,age,same,?_⟩
  by_contra missing
  exact off ⟨j,⟨age.live,missing,age.unprotected law.budget limit no⟩,
    Or.inr (.inl age.former)⟩

end
end Gacs.Paper.Seventeen.Locus
