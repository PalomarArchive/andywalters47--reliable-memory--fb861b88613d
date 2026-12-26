module

public import Gacs.Paper.S13.Issued

/-! Observation ages for the group of subrules.
Everything here is deterministic on one history. -/

@[expose] public section

namespace Gacs.Paper.Thirteen

open MeasureTheory Twelve
open scoped Classical ENNReal
noncomputable section

open Ten (Alphabet Input Period)

variable {S A : Type} {L : Alphabet S A} {Tr : Input S → A} {B : ℕ}
  {P : Period} {h : History ℤ S} {x : ℤ} {T t : Time}

/-- At any date the observed letter is either still
initial in the first dwell interval, or was produced
from a view strictly less than two upper periods old.
That view precedes the observed date by at least one
quarter of a lower period. -/
theorem recent (g : rightConstant h) (f : finiteSwitches h)
    (r : OnTime L Tr B P h x T) (e : t ≤ T) :
    (t < P.upper ∧ h x t = h x 0) ∨
      ∃ v, v+P.lower/4 ≤ t ∧ t < v+2*P.upper ∧
        Ten.produced L Tr (Ten.neighborhood L B (atTime h v) x) (h x t) := by
  obtain ⟨a,l,b,s,m⟩ := latest g f x t
  have d : t < a+P.upper := by
    by_contra! q
    obtain ⟨z,i,j,k⟩ := timely r (q.trans e)
    exact i.not_ge (m _ (j.trans q) k)
  by_cases p : a = 0
  · subst a; exact Or.inl ⟨by simpa using d,s⟩
  obtain ⟨u,c,k,_⟩ := prior f (lt_of_le_of_ne zero_le (Ne.symm p)) b
  obtain ⟨v,o,y,z⟩ := decision f r c k (l.trans e)
  have j := within r k (l.trans e)
  right
  refine ⟨v,y.trans l,?_,s.symm ▸ z⟩
  rw [two_mul,← add_assoc]
  exact d.trans_le (add_le_add_left (j.trans (add_le_add_left o.le _)) _)

variable {α : Type} {n : ℕ} {out : Bool} {site : ℕ → ℤ} {F : S → Track α}

def track (F : S → Track α) (site : ℕ → ℤ) (h : History ℤ S) : Wave α :=
  fun a i => F (h (site i) a)

/-- On the indicated columns, the actual transition
under the observed neighborhood projects onto the
maintenance subrule with a true age guard. No competing
write acts on this projection. -/
def applies (L : Alphabet S A) (Tr : Input S → A) (B : ℕ)
    (out : Bool) (site : ℕ → ℤ) (F : S → Track α) (h : History ℤ S) (N : ℕ) (T : Time) :=
  ∀ i < N, ∀ v, v ≤ T → ∀ y,
    Ten.produced L Tr (Ten.neighborhood L B (atTime h v) (site i)) y →
    F y = cellStep out (track F site h v) i True

/-- The upper period and atomicity tests entail both
timing premises of the local sweep. The only projections
used are those of the observed updates. -/
theorem from_tests (g : rightConstant h) (f : finiteSwitches h)
    (r : ∀ i < n+healSpan, OnTime L Tr B P h (site i) T)
    (rule : applies L Tr B out site F h (n+healSpan) T) :
    writes out n (P.lower/4) T (track F site h) ∧
    regularReads out n (2*P.upper) T (track F site h) := by
  constructor
  · intro i _ l t d
    rcases recent g f (r i l) d with a|⟨v,p,_,j⟩
    · exact Or.inl (congrArg F a.2)
    · exact Or.inr ⟨v,p,True,rule i l v (le_self_add.trans (p.trans d)) _ j⟩
  · intro i l u t p d
    have k : i < n+healSpan := l.trans_le (by omega)
    rcases recent g f (r i k) d with a|⟨v,q,z,j⟩
    · have v : P.upper ≤ 2*P.upper := by rw [two_mul]; exact le_self_add
      exact False.elim (a.1.not_ge (v.trans (le_add_self.trans p)))
    · have vt := le_trans (le_self_add : v ≤ v+P.lower/4) q
      have uv : u < v := lt_of_add_lt_add_right (p.trans_lt z)
      exact ⟨v,⟨uv.le,vt⟩,rule i k _ (vt.trans d) _ j⟩

/-- The local, timed result for a full colony. During
an uninterrupted stable interval of 6n upper dwells, a
damaged end of size n below the depth cap is restored
from one initially sound block of max-depth cells.
Other transition components and duties remain separate. -/
theorem correct_end (g : rightConstant h) (f : finiteSwitches h)
    (r : ∀ i < n+healSpan, OnTime L Tr B P h (site i) T)
    (rule : applies L Tr B out site F h (n+healSpan) T)
    {b : α} (seed : block out b n (track F site h 0)) (s : n < healSpan)
    (time : after P.upper (6*n) ≤ t) (d : t ≤ T)
    (i : ℕ) (k : i < n) : (F (h (site i) t)).field = b := by
  obtain ⟨a,j⟩ := from_tests g f r rule
  have z : 0 < P.lower := P.pos
  apply end_repaired (by positivity) a seed j s k _ d
  rwa [show after (2*P.upper) (3*n) = after P.upper (6*n) from by
    unfold after; push_cast; ring]

end
end Gacs.Paper.Thirteen
