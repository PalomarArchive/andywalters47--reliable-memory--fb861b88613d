module

public import Gacs.Paper.S17.ControlPort

/-! Lemma 17.2(1) → §20.2. The sibling read that
interrupted Purge permits one genuine horizontal step,
even if the next backward step crosses Finish. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene atCell)
open Gap15 (near)
variable {s : Level} {S D : Type} {A : Scene s S D} {I : Set ℤ} {x : ℤ}
    {a T t : Time} {f : Gap15.Fields A} {n : ℕ} {j : Bool}

/-- At an interior address, an ordinary sibling of a Member
is another Member. A nongerm and germ cannot share this link. -/
theorem inside_peer {z y : Cell s} (lz : Twelve.legal z.toHead) (ly : Twelve.legal y.toHead)
    (m : z.kind = .member) (e : ¬endCell j z.toHead)
    (h : sameWork z y j) (a : y.kind.live) : y.kind = .member := by
  have u := (inner_iff 0 _).mp ((placed 0 _ lz).1 m)
  have eq : index z.toHead = z.addr.val := Int.emod_eq_of_lt u.1 u.2
  have f := (Twelve.boundary j z.toHead y.toHead h.2.1).mpr e
  rw [eq] at f
  have w : innerAddr s y.addr := by
    rw [h.2.1,←f]
    exact (located 0 y.toHead).1
  rcases Gap15.cases_live a (fun g => by have := h.2.2.1.mpr g; rw [m] at this; contradiction)
    with b|⟨i,b⟩
  · exact b
  exact False.elim ((placed 0 _ ly).2 i b ((inner_iff 0 _).mpr w))

/-- A protecting peer costs at most one unit of the old-age
allowance and has the consecutive colony index. -/
theorem ancient_peer {z y : Cell s} (lz : Twelve.legal z.toHead) (ly : Twelve.legal y.toHead)
    (v : durable z n) (e : ¬endCell j z.toHead)
    (h : siblings z y j) (c : cutPair y z → y.kind = .member) :
    index y.toHead = index z.toHead + sign j ∧ durable y (n+1) := by
  rcases h.2.2.1 with q|q
  · refine ⟨(Twelve.boundary j z.toHead y.toHead q.2.1).mpr e,?_⟩
    rcases v with m|r
    · exact Or.inl (inside_peer lz ly m e q h.2.1)
    right
    rcases q.1 with ⟨_,_,b⟩|⟨_,b,_⟩ <;> omega
  refine ⟨q.1,?_⟩
  rcases q.2 with ⟨_,_,b⟩|⟨_,b⟩
  · exact Or.inr (by omega)
  exact Or.inl (c b)

namespace Scan
variable (b : Scan f I a T)
include b

/-- Every late live vertex of a confined trace has a legal
head, from its last tested write, including held intervals. -/
theorem regular_head (g : Detached A I a ⟨x,t⟩) (h : a+46*A.M.P.upper ≤ t)
    (d : t ≤ T) : Twelve.legal (atCell A ⟨x,t⟩).toHead := by
  have t₀ : a+A.M.P.upper ≤ t := le_trans (add_le_add_right
    (le_mul_of_one_le_left zero_le (by norm_num)) _) h
  obtain ⟨_,_,_,y⟩ := Gap15.recent_input b.ground (b.surveyed g.here t₀ d) g.live
    (le_add_self.trans t₀)
  exact b.work.table.place _ _ y g.live

/-- The read suppressing Purge determines a physical sibling
one body away. This vertex is also confined to the narrow area. -/
theorem across (g : Detached A I a ⟨x,t⟩) (h : a+46*A.M.P.upper ≤ t)
    (d : t ≤ T) (v : durable (atCell A ⟨x,t⟩) n)
    (e : ¬endCell j (atCell A ⟨x,t⟩).toHead)
    (q : supportsAt (neighborsAt A x t) j) :
    Detached A I a ⟨near A x j,t⟩ ∧
    index (atCell A ⟨near A x j,t⟩).toHead = index (atCell A ⟨x,t⟩).toHead + sign j ∧
    durable (atCell A ⟨near A x j,t⟩) (n+1) := by
  obtain ⟨⟨adj,k⟩,w⟩ := q
  change (view A.M.L A.F A.M.B (atTime A.h t) x).adjacent j at adj
  have eq := (location A.M.L A.F adj).2.2
  simp only [neighborsAt,basis,eq] at k w
  have act := (b.survey _ g.here t g.late d).2
  have p := from_peer (A:=A) (j:=j) act le_rfl
    (lt_add_of_pos_right _ (mul_pos (by norm_num) (A.M.P.pos.trans_le A.M.P.ordered))) k
  have z : Detached A I a ⟨near A x j,t⟩ := g.back g.late k.2.1
    ⟨_,.step (Or.inr (Or.inl p)) (.nil _)⟩
  exact ⟨z,ancient_peer (b.regular_head g h d) (b.regular_head z h d) v e k w⟩

end Scan

end
end Gacs.Paper.Seventeen
