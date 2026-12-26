module

public import Gacs.Paper.S13.Sibling

/-! D13.7. A run of n consecutive lattice sites is
parametrized from one endpoint by indices i<n. -/

@[expose] public section

namespace Gacs.Paper.Thirteen

open MeasureTheory Twelve
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {x y : Cell s} {j : Bool}

def pathPos (s : Level) (z : ℤ) (j : Bool) (i : ℕ) :=
  z+((i:ℤ)*sign j)*s.B

/-- Consecutive positions along a path in either
direction are physical neighbors at exactly one B. -/
theorem path_step (s : Level) (z : ℤ) (j : Bool) (i : ℕ) :
    pathPos s z j (i+1) = neighborSite s (pathPos s z j i) j := by
  unfold pathPos neighborSite; push_cast; ring

def domain (j : Bool) (c : ℕ → Cell s) (n : ℕ) :=
  (∀ i < n, (c i).kind.live) ∧
  ∀ i, i+1 < n → siblings (c i) (c (i+1)) j

def full (c : ℕ → Cell s) :=
  domain true c s.Q ∧ ∀ i < s.Q, index (c i).toHead = (i:ℤ)

def relatives (x y : Cell s) (k : ℕ) :=
  0 < k ∧ ∃ c : ℕ → Cell s, c 0 = x ∧ c k = y ∧ domain true c (k+1)

def onePeriod (j : Bool) (c : ℕ → Cell s) (n : ℕ) :=
  domain j c n ∧ ∀ i, i+1 < n → common (c i) (c (i+1))

/-- Being on the same side of the cut and straddling
it are mutually exclusive, for the actual U values. -/
theorem no_both (a : common x y) (b : straddle x y) : False := by
  have q := stages s
  simp only [common,straddle,ahead,layer,cutPair] at a b
  omega

/-- Even a straddling link has consecutive address
residues. -/
theorem linked_mod (h : siblings x y j) :
    index y.toHead = (index x.toHead + sign j) % s.Q := by
  rcases h.2.2.1 with a|b
  · unfold index; rw [a.2.1,Int.emod_add_emod]
  · rw [← b.1]
    exact (Int.emod_emod _ _).symm

/-- No crossing between colonies is possible at a
straddling link. Elsewhere the only obstruction to being
in the same colony is being an endcell. -/
theorem same_colony (h : siblings x y j) :
    index y.toHead = index x.toHead + sign j ↔ ¬endCell j x.toHead := by
  rcases h.2.2.1 with a|b
  · exact boundary _ _ _ a.2.1
  · have l := (located 0 y.toHead).1
    have e := b.1
    refine ⟨?_,fun _ => e⟩
    intro _ t
    cases j <;> simp only [innerAddr,endCell,endAddr,sign,Bool.false_eq_true,ite_true,
      ite_false] at l e t <;> omega

variable {c : ℕ → Cell s} {n : ℕ}

/-- Every domain has a single color under variant 1,
even if its work period is not uniform. -/
theorem same_color (d : domain j c n) {i : ℕ} (l : i < n) :
    (c i).color = (c 0).color := by
  induction i with
  | zero => rfl
  | succ i ih => exact (link_facts _ _ _ (d.2 _ l)).2.1.symm.trans (ih (by omega))

/-- Every relative in the sense of the printed
existential completion has the same color. -/
theorem related_color {k : ℕ} (r : relatives x y k) : x.color = y.color := by
  obtain ⟨_,c,rfl,rfl,d⟩ := r
  exact (same_color d (Nat.lt_succ_self k)).symm

/-- In a length-Q rightward domain, checking the
first residue suffices to check all of full coverage. -/
theorem starts_full (d : domain true c s.Q) (a : index (c 0).toHead = 0) : full c := by
  refine ⟨d,?_⟩
  intro i l
  induction i with
  | zero => simpa using a
  | succ i ih =>
    rw [linked_mod (d.2 i l),ih (by omega)]
    simp only [sign,ite_true,Nat.cast_succ]
    exact Int.emod_eq_of_lt (by omega) (by omega)

/-- Over one work period a rightward domain has
consecutive actual signed addresses as well as residues. -/
theorem raw_run (d : onePeriod true c n) : addressed (fun i => (c i).toHead) n := by
  intro i l
  rcases (d.1.2 i l).2.2.1 with a|b
  · exact a.2.1
  · exact False.elim (no_both (d.2 i l) b.2)

/-- A legal same-period domain covering a whole
colony must have at least one non-channel cell. -/
theorem not_channels (d : onePeriod true c s.Q) (a : ∀ i < s.Q, valid (c i)) :
    ¬∀ i < s.Q, ∃ j, (c i).kind = .channel j :=
  no_channel_cover (raw_run d) (fun i l => (a i l).1)

end
end Gacs.Paper.Thirteen
