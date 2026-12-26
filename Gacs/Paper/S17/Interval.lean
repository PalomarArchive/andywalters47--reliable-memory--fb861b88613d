module

public import Gacs.Paper.S17.Exposed

/-! Lemmas 14.18 and 17.2 to §§15 and 20. Follow a surviving
Member through the lag of the actual animation observation,
retaining the earlier neighbourhood reads of that donor. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene atCell Ground)
variable {s : Level} {S D : Type} {A : Scene s S D} {j : Bool}
    {y : ℤ} {u v t : Time} {k : S → Bool}

/-- The conditions during an outstanding animation. Only the donor
itself must stay live. Its earlier read may see a vacant, latent or
otherwise invisible recipient. -/
structure InFlight (A : Scene s S D) (y : ℤ) (j : Bool) (u t : Time) : Prop where
  live : ∀ b, u ≤ b → b ≤ t → (A.F (A.h y b)).kind.live
  observed : ∀ b, u < b → b ≤ t → switch A.h y b → Fourteen.guard A.M A.h y b true
  dead : ∀ b, u < b + A.M.P.upper → b < t →
    ¬seenLetter A.M.L (A.h (Ten.shift y j A.M.B) b)

/-- Any change during service has a genuine earlier read. When
that read predates the pending observation the donor letter at
those two dates is equal. -/
theorem donor_read (a : Ground A) (r : InFlight A y j u t)
    (b : u ≤ v) (l : v ≤ t) (d : A.h y v ≠ A.h y u) :
    ∃ i, i+A.M.P.lower/4 ≤ v ∧ i < v ∧ u < i+A.M.P.upper ∧
      (u ≤ i ∨ A.h y i = A.h y u) ∧
      Ten.produced A.M.L A.M.Tr (Ten.neighborhood A.M.L A.M.B (atTime A.h i) y)
        (A.h y v) := by
  obtain ⟨z,m,p,eq,e⟩ := latest a.regular.right a.regular.finite y v
  have lt : u < z := by
    obtain ⟨i,g,h,w⟩ := change_between a.regular.right b d
    exact g.trans_le (e _ h w)
  obtain ⟨w,o,q,_⟩ := prior a.regular.finite (zero_le.trans_lt lt) p
  have present : A.M.L.present (A.h y w) := by
    rcases le_total w u with f|f
    · rw [← throughout a.regular.right q f lt]
      exact (a.letters _ (r.live u le_rfl (b.trans l))).1
    exact (a.letters _ (r.live w f (q.1.le.trans (m.trans l)))).1
  obtain ⟨i,g,h,x,y₀,z₀⟩ := observation a.tests a.regular.right a.regular.finite
    o q present (r.observed z lt (m.trans l) p)
  refine ⟨i,h.trans m,?_,lt.trans x,?_,by rwa [eq]⟩
  · exact (lt_add_of_pos_right _ (by have := A.M.P.pos; positivity : 0 < A.M.P.lower/4)).trans_le
      (h.trans m)
  rcases le_total u i with j₀|j₀
  · exact Or.inl j₀
  exact Or.inr (y₀.trans (throughout a.regular.right q (g.le.trans j₀) lt).symm)

/-- Across the whole pending interval, the initially frozen donor
cannot change the four fields determining the new sibling edge.
No common switch time is required. -/
theorem retained_mark (a : Ground A) (r : InFlight A y j u t)
    (p : MemberUpdates A k) (m : (A.F (A.h y u)).kind = .member)
    (e : ¬endCell j (A.F (A.h y u)).toHead) (z : (A.F (A.h y u)).frozen.val ≠ 0)
    (l : u ≤ t) :
    (A.F (A.h y t)).frozen.val ≠ 0 ∧
    sameCore (A.F (A.h y u)).toCell (A.F (A.h y t)).toCell := by
  have gain : 0 < A.M.P.lower/4 := by have := A.M.P.pos; positivity
  let R := fun v : Time => (A.F (A.h y v)).frozen.val ≠ 0 ∧
    sameCore (A.F (A.h y u)).toCell (A.F (A.h y v)).toCell
  have init : ∀ i, A.h y i = A.h y u → R i := by
    intro i w
    unfold R
    rw [w]
    exact ⟨z,hold_core _⟩
  have b : ∀ n : ℕ, ∀ v, u ≤ v → v ≤ t → v < (n:Time)*(A.M.P.lower/4) → R v := by
    intro n
    induction n with
    | zero =>
      intro v _ _ q
      simp only [Nat.cast_zero,zero_mul] at q
      exact (q.not_ge zero_le).elim
    | succ n ih =>
      intro v l₀ g w
      by_cases q : A.h y v = A.h y u
      · exact init v q
      obtain ⟨i,d,f,o,h₀,h₁⟩ := donor_read a r l₀ g q
      have old : R i := by
        rcases h₀ with b|b
        · rw [Nat.cast_succ,add_mul,one_mul] at w
          exact ih i b (f.le.trans g) (lt_of_add_lt_add_right (d.trans_lt w))
        exact init i b
      have mem : (A.F (atTime A.h i y)).kind = .member := old.2.1.trans m
      have ne : ¬endCell j (A.F (atTime A.h i y)).toHead := by
        change ¬endCell j (A.F (A.h y i)).toHead
        unfold endCell index
        rw [old.2.2.1]
        exact e
      obtain ⟨x₀,t₀⟩ := marked_donor p h₁ mem (r.live v l₀ g) ne (r.dead i o (f.trans_le g))
      exact ⟨x₀,core_next old.2 (t₀ old.1)⟩
  obtain ⟨n,p₀⟩ := exists_nat_gt (t/(A.M.P.lower/4))
  exact (b n t l le_rfl ((div_lt_iff₀ gain).mp p₀))

/-- Project the fields of the surviving donor needed to
derive the new sibling relation. -/
theorem retained_donor (a : Ground A) (r : InFlight A y j u t)
    (p : MemberUpdates A k) (m : (A.F (A.h y u)).kind = .member)
    (e : ¬endCell j (A.F (A.h y u)).toHead) (z : (A.F (A.h y u)).frozen.val ≠ 0)
    (l : u ≤ t) :
    sameCore (A.F (A.h y u)).toCell (A.F (A.h y t)).toCell :=
  (retained_mark a r p m e z l).2

end
end Gacs.Paper.Seventeen
