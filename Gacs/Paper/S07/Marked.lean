module

public import Gacs.Paper.S07.Coin

/-! §7.4. A nearby matrix loses at most twice the entrywise
error on the deterministic field. The union of a bad computation
and a specified coin costs at most half plus that error. -/

@[expose] public section

namespace Gacs.Paper.Seven

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open Wide (Noise upper Obeys)
open scoped ENNReal Classical
noncomputable section


variable {q : ℕ} {V : Rectangle} {n : ℕ}

/-- Cover a single transition using just the part of the
parent rectangle after date n through the update at n+1. -/
theorem single_update {P : Noise q} {d : ℝ≥0∞} (hit : inside V n)
    (K : SubsetMap q) (h : ∀ r, outlay P r (K r) ≤ d) :
    covers P (region V) {w | enters V K n w} d := by
  let A : Question q := ⟨fun _ => Set.univ,K,fun _ => Set.subset_univ _⟩
  let W : Rectangle := ⟨V.left,V.right,max V.low n,(n:Time)+1⟩
  have sub : region W ⊆ region V := fun _ hz =>
    ⟨hz.1,(le_max_left _ _).trans_lt hz.2.1,hz.2.2.trans hit.2.2⟩
  refine monotone (first_paid A W (b := d) ⟨fun _ => rfl,h⟩) sub ?_ le_rfl
  intro w hw
  have mem : inside W n := ⟨hit.1,max_lt hit.2.1 (lt_add_one _),le_rfl⟩
  refine ⟨n,?_,⟨mem,Set.mem_univ _⟩,hw⟩
  rintro j l ⟨a,_⟩
  have ge : (j:Time)+1 ≤ n := by rw [← Nat.cast_succ]; exact Nat.cast_le.mpr l
  exact (ge.trans (le_max_right V.low n)).not_gt a.2.1

variable (Tr : MarkedRule q)

def wrong : SubsetMap (q+1) := fun r => {s | Det s ≠ Tr r}
def wrongOr (j : Bool) : SubsetMap (q+1) := fun r => {s | Det s ≠ Tr r ∨ Rand s = j}

/-- Failure on Det excludes exactly the two intended letters. -/
theorem wrong_set (r) :
    wrong Tr r = ({attach (Tr r) false} ∪ {attach (Tr r) true} : Set _)ᶜ := by
  ext s
  constructor
  · intro h e
    rcases e with e | e
    · exact h (e ▸ det_attach _ _)
    · exact h (e ▸ det_attach _ _)
  · intro h e
    have eq : s = attach (Tr r) (Rand s) := by rw [← e,attach_back]
    apply h
    cases j : Rand s
    · exact Or.inl (eq.trans (by rw [j]))
    · exact Or.inr (eq.trans (by rw [j]))

/-- Either an incorrect Det or the requested coin excludes
exactly the correct letter with the opposite coin. -/
theorem wrongOr_set (r) (j) :
    wrongOr Tr j r = ({attach (Tr r) (!j)} : Set _)ᶜ := by
  ext s
  change (Det s ≠ Tr r ∨ Rand s = j) ↔ s ≠ attach (Tr r) (!j)
  constructor
  · rintro e rfl
    simp [det_attach,rand_attach] at e
  · intro h
    by_cases e : Det s = Tr r
    · right
      by_contra ne
      have inv : Rand s = !j := by cases j <;> cases k : Rand s <;> simp_all
      exact h (by rw [← inv,← e,attach_back])
    · exact Or.inl e

variable {Tr : MarkedRule q} {Q : Noise (q+1)} {ε : ℝ}

/-- The noise surrounds the marked rule with rate at most ε. -/
def Nearby (Tr : MarkedRule q) (Q : Noise (q+1)) (ε : ℝ) := Q.table = fair Tr ∧ Q.rate ≤ ε

/-- A set of letters with a wrong deterministic part has no mass of its own. -/
theorem wrong_mass (r) : Strong.mass (fair Tr) r (wrong Tr r).toFinset = 0 :=
  Finset.sum_eq_zero fun s hs => fair_other Tr r s (Set.mem_toFinset.mp hs)

/-- One good letter has mass one half, and so has everything else together. -/
theorem half_mass (r) (j : Bool) :
    Strong.mass (fair Tr) r (wrongOr Tr j r).toFinset = 1/2 ∧
      Strong.mass (fair Tr) r ((wrongOr Tr j r)ᶜ).toFinset = 1/2 := by
  have one : Strong.mass (fair Tr) r ((wrongOr Tr j r)ᶜ).toFinset = 1/2 := by
    have e : ((wrongOr Tr j r)ᶜ).toFinset = {attach (Tr r) (!j)} := by
      ext s
      simp only [Set.mem_toFinset,Finset.mem_singleton,wrongOr_set,compl_compl,Set.mem_singleton_iff]
    rw [e,Strong.mass,Finset.sum_singleton,fair_entry]
  refine ⟨?_,one⟩
  have all : Strong.mass (fair Tr) r (wrongOr Tr j r).toFinset +
      Strong.mass (fair Tr) r ((wrongOr Tr j r)ᶜ).toFinset = 1 := by
    rw [Set.toFinset_compl]
    exact (Finset.sum_add_sum_compl _ _).trans ((fair Tr).total r)
  linarith

theorem outlay_near (h : Nearby Tr Q ε) {r} {S : Set (Word (q+1))} {m : ℝ}
    (k : Strong.mass (fair Tr) r S.toFinset = m) : outlay Q r S ≤ ENNReal.ofReal (m+ε) := by
  unfold outlay
  rw [h.1,k]
  exact ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (by linarith [h.2]))

/-- A wrong deterministic field costs the noise rate. The old bound was twice
that, and is kept so that later files need no change. -/
theorem wrong_paid (h : Nearby Tr Q ε) (a : inside V n) :
    covers Q (region V) {w | enters V (wrong Tr) n w} (ENNReal.ofReal (2*ε)) :=
  single_update a _ fun r => (outlay_near h (wrong_mass r)).trans
    (ENNReal.ofReal_le_ofReal (by linarith [Q.pos,h.2]))

theorem wrongOr_paid (h : Nearby Tr Q ε) (a : inside V n) (j) :
    covers Q (region V) {w | enters V (wrongOr Tr j) n w} (ENNReal.ofReal (1/2+ε)) :=
  single_update a _ fun r => outlay_near h (half_mass r j).1

/-- Both sides of the coin are priced. The four-coin step needs this. -/
theorem sides (h : Nearby Tr Q ε) (r) (j) :
    outlay Q r (wrongOr Tr j r) ≤ ENNReal.ofReal (1/2+ε) ∧
      outlay Q r (wrongOr Tr j r)ᶜ ≤ ENNReal.ofReal (1/2+ε) :=
  ⟨outlay_near h (half_mass r j).1,outlay_near h (by convert (half_mass r j).2)⟩

/-- The predecessor in (7.8) can be read at the half step. -/
theorem half_read (w : Paths q) (x : ℤ) (n : ℕ) :
    triple (atTime (hold w) ((n:Time)+1/2)) x = localRow line w n x := by
  have e : ⌊(n:Time)+1/2⌋₊ = n := by
    rw [Nat.floor_eq_iff zero_le]
    exact ⟨le_self_add,add_lt_add_right (by norm_num) _⟩
  simp only [triple,atTime,hold,e,localRow,line]

end
end Gacs.Paper.Seven
