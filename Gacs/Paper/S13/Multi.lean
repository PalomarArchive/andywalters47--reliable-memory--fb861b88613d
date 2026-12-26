module

public import Gacs.Paper.S13.Reach

/-! A member inside a possibly mixed multi-domain
with two nongerm endpoints, Lemma 13.14(a). -/

@[expose] public section

namespace Gacs.Paper.Thirteen

open MeasureTheory Twelve
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {c : ℕ → Cell s} {n m : ℕ} {j : Bool}

def walk (c : ℕ → Cell s) (j : Bool) (n : ℕ) :=
  ∀ i < n, step (c i) (c (i+1)) j

/-- Along each prefix from a legitimate nongerm edge,
the distance from that end is at most the step count,
or the path is still on the initial arm. -/
theorem reached (w : walk c j n) (ok : ∀ i ≤ n, valid (c i))
    (sizing : n < s.Q) (p : legitimate (c 0) j) (k : (c 0).kind ≠ .germ)
    (l : m ≤ n) :
    toEnd j (c m) ≤ (m:ℤ) ∨ approaching j (c m) m := by
  induction m with
  | zero => simpa using first_reach p k
  | succ i ih =>
    have u : i < n := by omega
    rcases ih u.le with a|b
    · have e := step_dist (w _ u)
      left; omega
    · by_cases d : endCell j (c (i+1)).toHead
      · left; rw [toEnd_zero.mpr d]; omega
      right
      exact approach_step (u.trans sizing) (ok _ u.le) (ok _ l) (w _ u) b d

/-- Any member reached from such an endpoint is
at least as many steps away as its colony distance. -/
theorem member_cost (w : walk c j n) (ok : ∀ i ≤ n, valid (c i))
    (sizing : n < s.Q) (p : legitimate (c 0) j) (k : (c 0).kind ≠ .germ)
    (l : m ≤ n) (z : (c m).kind = .member) :
    toEnd j (c m) ≤ (m:ℤ) := by
  rcases reached w ok sizing p k l with a|b
  · exact a
  · have e := b.1
    simp [Kind.extension,z] at e

/-- A multi-domain can be traversed from either
endpoint. This includes the protected-end junctions. -/
theorem two_walks (d : multiDomain c (n+1)) :
    walk c false n ∧ walk (fun i => c (n-i)) true n := by
  constructor
  · intro i e
    exact d.2 i (by omega)
  · intro i e
    have h := d.2 (n-(i+1)) (by omega)
    rw [show n-(i+1)+1=n-i by omega] at h
    rcases h with f|f
    · exact Or.inl (swap _ _ _ f)
    · exact Or.inr ⟨f.2.1,f.1,f.2.2.2,f.2.2.1⟩

/-- The nongerm portion of Lemma 13.14(a), with
cuts and protected junctions. No maximality is needed
until one turns the unprotected side into exposure. -/
theorem member_short (d : multiDomain c (n+1)) (ok : ∀ i ≤ n, valid (c i))
    (short : n+1 < s.Q) (z : (c 0).kind ≠ .germ) (u : (c n).kind ≠ .germ)
    (l : m ≤ n) (mem : (c m).kind = .member) :
    ¬legitimate (c 0) false ∨ ¬legitimate (c n) true := by
  by_contra! h
  obtain ⟨a,b⟩ := two_walks d
  have e := member_cost a ok (by omega) h.1 z l mem
  have g := member_cost b (fun i _ => ok _ (by omega)) (by omega) h.2 u
    (by omega : n-m ≤ n) (show (c (n-(n-m))).kind = .member by
      rwa [show n-(n-m) = m by omega])
  rw [show n-(n-m) = m by omega] at g
  simp only [toEnd,ite_true,Bool.false_eq_true,ite_false] at e g
  omega

/-- When both outer neighbors are absent as siblings,
the preceding result yields an actual exposed side. -/
theorem lemma1314_member (d : multiDomain c (n+1)) (ok : ∀ i ≤ n, valid (c i))
    (short : n+1 < s.Q) (z : (c 0).kind ≠ .germ) (u : (c n).kind ≠ .germ)
    (l : m ≤ n) (mem : (c m).kind = .member)
    {a b : Ten.Input (Cell s)} (first : a.center = c 0) (last : b.center = c n)
    (left : ¬ paired a false) (right : ¬ paired b true) :
    exposed a false ∨ exposed b true := by
  rcases member_short d ok short z u l mem with e|e
  · left; refine ⟨?_,left,?_⟩ <;> rw [first]
    · exact d.1 0 (by omega)
    · exact e
  · right; refine ⟨?_,right,?_⟩ <;> rw [last]
    · exact d.1 n (by omega)
    · exact e

end
end Gacs.Paper.Thirteen
