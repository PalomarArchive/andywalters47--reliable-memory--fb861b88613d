module

public import Gacs.Paper.S17.Couple

/-! Lemma 17.2 part 4 for §20. A pair of shoulders using
the actual finite rule becomes a single chain of physical siblings
under the stated pre-contact field and timing hypotheses. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {v w : Beam s} {N T t : ℕ}

/-- The two local histories and their service guarantees realize
the coupled correction process up to its first contact. -/
theorem realizes (h : Pairing v w T N) : Rejoin (bank v) (bank w) T N := by
  refine ⟨odd_seam h,?_,?_,?_⟩
  · intro t p u i k
    have z := invariant h p.le u
    exact step (h.call _ p z.apart).1 z.low z.left k
  · intro t p u i k
    have z := invariant h p.le u
    exact step (h.call _ p z.apart).2 z.high z.right k
  · intro u t p b g
    have z := h.fair (invariant h le_rfl u).apart
    rcases g with rfl|rfl
    · exact z.1 t p
    exact z.2 t p

def inwardLinks (v : Beam s) (t : ℕ) :=
  ∀ i, i < v.d → siblings (v.cell t i).toCell (v.cell t (i+1)).toCell (!v.toward)

def sewn (v w : Beam s) (t : ℕ) :=
  joinedAt v w t ∧ inwardLinks v t ∧ inwardLinks w t

def available (v w : Beam s) :=
  -1 ≤ line v 0 v.d + v.d + (line w 0 w.d + w.d)

/-- With sufficient room between the outer retained ages and service
at every link, the first near-end match leaves both shoulder domains
intact, within the stated linear bound. -/
theorem close (h : Pairing v w T N) (r : available v w)
    (a : 2*v.d*T ≤ N) (b : 2*w.d*T ≤ N) : ∃ t, t ≤ N ∧ sewn v w t := by
  obtain ⟨t,l,z,x,y⟩ := joined (realizes h) r a b
  refine ⟨t,l,?_,chain_links v x,chain_links w y⟩
  apply adjacent (h.meet t l) (represents_line v t 0) (represents_line w t 0)
  change line v t 0 + line w t 0 = -1 ∨ line v t 0 + line w t 0 = 1 at z
  unfold line potential signed at z
  rw [h.opposed] at z
  cases k : v.rise <;> simp [k] at z <;> omega

/-- A pre-damage path of actual sibling cells, with lifted ages
compatible at its retained endpoints, gives the required room.
Its interior need not survive. -/
theorem inherited {v w : Beam s} {n : ℕ}
    (old : ℕ → Cell s) (age : ℕ → ℤ) (j : Bool)
    (last : n = v.d+1+w.d)
    (r : ∀ i, i ≤ n → represents (old i) (age i))
    (m : ∀ i, i < n → Matched (old i) (old (i+1)) j)
    (e : ∀ i, i < n → siblings (old i) (old (i+1)) j)
    (short : ∀ i, i < n → |2*(age (i+1) - age i)| < s.U)
    (a : potential v.rise (old 0) (age 0) ≤ line v 0 v.d)
    (b : -potential v.rise (old n) (age n) ≤ line w 0 w.d) :
    available v w := by
  have g : ∀ i, i ≤ n → potential v.rise (old i) (age i) ≤
      potential v.rise (old 0) (age 0) + (i:ℤ) := by
    intro i
    induction i with
    | zero => intro; omega
    | succ i ih =>
      intro k
      have z := ih (by omega)
      have u := abs_lt.mp (short i k)
      have h := joined_height (m i k) (r i (by omega)) (r _ k) u.1 u.2.le (e i k)
      cases pk : v.rise <;> simp [potential,signed,pk] at z ⊢ <;> omega
  have q := g n le_rfl
  unfold available
  omega

end
end Gacs.Paper.Seventeen
