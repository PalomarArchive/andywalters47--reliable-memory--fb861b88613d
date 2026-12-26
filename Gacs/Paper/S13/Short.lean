module

public import Gacs.Paper.S13.Exposure

/-! Part of Lemma 13.14 needed to remove short
member fragments on pp.169–170. No conclusion here
for germs or an isolated arm without a member. -/

@[expose] public section

namespace Gacs.Paper.Thirteen

open MeasureTheory Twelve
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {x : Cell s} {j : Bool} {c : ℕ → Cell s} {n : ℕ}

/-- Any legitimate left edge strictly short of the
right arm has raw address at most zero, if nongerm. -/
theorem left_of_member (v : valid x) (a : legitimate x false)
    (ng : x.kind ≠ .germ) (k : x.addr.val < s.Q) : x.addr.val ≤ 0 := by
  by_contra! h
  have e : ¬endCell false x.toHead := by
    simp only [endCell,endAddr,index,Bool.false_eq_true,ite_false,
      Int.emod_eq_of_lt h.le k]
    omega
  have u := (side_of_extension v (extension_here a e ng).1).1
  simp [arm] at u
  omega

/-- Any legitimate right edge strictly beyond the
left arm has raw address at least Q−1, if nongerm. -/
theorem right_of_member (v : valid x) (a : legitimate x true)
    (ng : x.kind ≠ .germ) (k : 0 ≤ x.addr.val) : (s.Q:ℤ)-1 ≤ x.addr.val := by
  by_contra! h
  have e : ¬endCell true x.toHead := by
    simp only [endCell,endAddr,index,ite_true,Int.emod_eq_of_lt k (by omega : x.addr.val < s.Q)]
    omega
  have u := (side_of_extension v (extension_here a e ng).1).1
  simp [arm] at u
  omega

/-- Germ membership is constant throughout a
one-period domain. -/
theorem germ_domain (d : onePeriod j c n) {i : ℕ} (l : i < n) :
    (c i).kind = .germ ↔ (c 0).kind = .germ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rcases (d.1.2 i l).2.2.1 with a|b
    · exact a.2.2.1.symm.trans (ih (by omega))
    · exact False.elim (no_both (d.2 i l) b.2)

/-- In a single work period, a segment of fewer than
Q cells containing a member has at least one unprotected
endpoint. The endpoints may themselves be extensions. -/
theorem fragment (d : onePeriod true c (n+1))
    (ok : ∀ i ≤ n, valid (c i)) (short : n+1 < s.Q)
    {m : ℕ} (k : m ≤ n) (member : (c m).kind = .member) :
    ¬legitimate (c 0) false ∨ ¬legitimate (c n) true := by
  by_contra! g
  have e : (c 0).kind ≠ .germ := by
    rw [ne_eq,← germ_domain d (show m < n+1 from by omega),member]; simp
  have f : (c n).kind ≠ .germ :=
    fun b => e ((germ_domain d (Nat.lt_succ_self _)).mp b)
  have u := (ok m k).1
  simp only [Twelve.legal,member,innerAddr] at u
  have p : (c m).addr.val = (c 0).addr.val+(m:ℤ) :=
    offset (raw_run d) (by omega : m < n+1)
  have q : (c n).addr.val = (c 0).addr.val+(n:ℤ) :=
    offset (raw_run d) (Nat.lt_succ_self _)
  have a := left_of_member (ok 0 (by omega)) g.1 e (by omega)
  have b := right_of_member (ok n le_rfl) g.2 f (by omega)
  omega

/-- A short maximal domain of the above kind has an
exposed edge in the original decision predicate. -/
theorem fragment_exposed (d : onePeriod true c (n+1))
    (ok : ∀ i ≤ n, valid (c i)) (short : n+1 < s.Q)
    {m : ℕ} (k : m ≤ n) (member : (c m).kind = .member)
    {u v : Ten.Input (Cell s)} (l : u.center = c 0) (r : v.center = c n)
    (first : ¬paired u false) (last : ¬paired v true) :
    exposed u false ∨ exposed v true := by
  rcases fragment d ok short k member with a|b
  · left; refine ⟨?_,first,?_⟩ <;> rw [l]
    · exact d.1.1 0 (by omega)
    · exact a
  · right; refine ⟨?_,last,?_⟩ <;> rw [r]
    · exact d.1.1 n (by omega)
    · exact b

end
end Gacs.Paper.Thirteen
