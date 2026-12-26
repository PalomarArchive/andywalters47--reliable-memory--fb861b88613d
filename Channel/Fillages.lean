module

public import Channel.Filltime

/-! CLAUDE_1, 24 December 2026. §21.4. **The ages in the filled gap.** Siblings differ by at most one age, so the arm which fills the gap stays in the
work ages of its row up to one row length. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot Gacs.Paper.Frontier.WorkBand
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1600000

variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y e r : ℤ} {A K m : ℕ} {lo S L H t : Time}

/-- Siblings of a cell which is not at its first or last age are at most one age apart. -/
theorem ages_beside {s : Level} {c y : Thirteen.Cell s} {dir : Bool} (h : siblings c y dir) (y0 : 0 < y.age.val)
    (low : y.age.val+1 < s.U) : c.age.val ≤ y.age.val+1 ∧ y.age.val ≤ c.age.val+1 := by
  obtain ⟨_,_,w,_,_⟩ := h
  rcases w with ⟨k,_⟩|⟨_,cross,_,_⟩
  · rcases k with ⟨_,l⟩|⟨_,l⟩ <;> unfold Thirteen.layer at l <;> omega
  · rcases cross with ⟨_,l⟩|⟨_,l⟩ <;> unfold Thirteen.cutPair at l <;> omega

/-- A chain of siblings from a cell of age A on. -/
theorem chain_ages {s : Level} (f : ℕ → Thirteen.Cell s) (dir : Bool) (root : (f 0).age.val = A) (low : K+1 < A) (high : A+K+1 < s.U)
    (link : ∀ m < K, siblings (f (m+1)) (f m) dir) : ∀ m ≤ K, (f m).age.val ≤ A+m ∧ A ≤ (f m).age.val+m := by
  intro m
  induction m with
  | zero => intro _; omega
  | succ m ih =>
    intro h
    have a := ih (by omega)
    have := ages_beside (link m (by omega)) (by omega) (by omega)
    omega

theorem Rowpair.right_all (G : Rowpair j x e r K lo S L H)
    (work : ∀ t, L ≤ t+4000000000*((j.s.Q*highN j.s:ℕ):Time) → t ≤ H → K+2 ≤ heightAt j e (j.s.Q-1) t ∧ heightAt j e (j.s.Q-1) t ≤ j.s.compute)
    (Lt : L ≤ t) (tH : t ≤ H) (m : ℕ) (mK : m < K) (at' : y = e+((j.s.Q:ℤ)+m)*j.s.B) :
    (j.data y t).kind = .channel true ∧ Ballot.ageAt j y t < j.s.process ∧ ((j.data y t).core.val.addr.val:ℤ) = j.s.Q+m := by
  have big := vast G.fund G.R G.K4
  have few := G.few
  have Q1 := (stages j.s).1
  have pr : j.s.process = j.s.compute+j.s.compute := rfl
  have w := work t (Lt.trans le_self_add) tH
  have all := fun m mK => G.right_arm work Lt tH m mK
  have root : (j.data (rootAt j e+((0:ℕ):ℤ)*j.s.B) t).core.val.age.val = heightAt j e (j.s.Q-1) t := by
    have : rootAt j e+((0:ℕ):ℤ)*j.s.B = Nineteen.place j.s e (j.s.Q-1) := by
      unfold rootAt pt Nineteen.place
      have : ((j.s.Q-1:ℕ):ℤ) = (j.s.Q:ℤ)-1 := by omega
      rw [this]; push_cast; ring
    rw [this]; rfl
  have c := chain_ages (s := j.s) (K := K) (fun m => (j.data (rootAt j e+(m:ℤ)*j.s.B) t).core.val) false root (by omega) (by omega)
    (fun m mK => (all m mK).2.2.1) (m+1) mK
  have ey : y = rootAt j e+((m+1:ℕ):ℤ)*j.s.B := by rw [at']; unfold rootAt pt; push_cast; ring
  subst ey
  refine ⟨(all m mK).2.1,?_,(all m mK).2.2.2⟩
  change (j.data (rootAt j e+((m+1:ℕ):ℤ)*j.s.B) t).core.val.age.val < _
  have := c.1
  omega

theorem Rowpair.left_all (G : Rowpair j x e r K lo S L H)
    (work : ∀ t, L ≤ t+4000000000*((j.s.Q*highN j.s:ℕ):Time) → t ≤ H → K+2 ≤ heightAt j r 0 t ∧ heightAt j r 0 t ≤ j.s.compute)
    (past : ∀ t, S ≤ t → t ≤ H → ∀ k < j.s.Q, j.s.compute+269*j.s.Q < heightAt j e k t)
    (Lt : L ≤ t) (tH : t ≤ H) (m : ℕ) (mK : m < K) (at' : y = r-((m:ℤ)+1)*j.s.B) :
    (j.data y t).kind = .channel false ∧ Ballot.ageAt j y t < j.s.process ∧ ((j.data y t).core.val.addr.val:ℤ) = -((m:ℤ)+1) := by
  have big := vast G.fund G.R G.K4
  have few := G.few
  have Q1 := (stages j.s).1
  have pr : j.s.process = j.s.compute+j.s.compute := rfl
  have w := work t (Lt.trans le_self_add) tH
  have all := fun m mK => G.left_arm work past Lt tH m mK
  have root : (j.data (r-((0:ℕ):ℤ)*j.s.B) t).core.val.age.val = heightAt j r 0 t := by
    have : r-((0:ℕ):ℤ)*j.s.B = Nineteen.place j.s r 0 := by unfold Nineteen.place; push_cast; ring
    rw [this]; rfl
  have c := chain_ages (s := j.s) (K := K) (fun m => (j.data (r-(m:ℤ)*j.s.B) t).core.val) true root (by omega) (by omega)
    (fun m mK => (all m mK).2.2.1) (m+1) mK
  have ey : y = r-((m+1:ℕ):ℤ)*j.s.B := by rw [at']; push_cast; ring
  subst ey
  refine ⟨(all m mK).2.1,?_,(all m mK).2.2.2⟩
  change (j.data (r-((m+1:ℕ):ℤ)*j.s.B) t).core.val.age.val < _
  have := c.1
  omega

/-- The right arm has the color of the last cell of its row. -/
theorem Rowpair.right_ink (G : Rowpair j x e r K lo S L H)
    (work : ∀ t, L ≤ t+4000000000*((j.s.Q*highN j.s:ℕ):Time) → t ≤ H → K+2 ≤ heightAt j e (j.s.Q-1) t ∧ heightAt j e (j.s.Q-1) t ≤ j.s.compute)
    (Lt : L ≤ t) (tH : t ≤ H) (m : ℕ) (mK : m < K) (at' : y = e+((j.s.Q:ℤ)+m)*j.s.B) :
    (j.data y t).core.val.color = (j.data (Nineteen.place j.s e (j.s.Q-1)) t).core.val.color := by
  have Q1 := (stages j.s).1
  have c (k) (kK : k ≤ K) : (j.data (rootAt j e+(k:ℤ)*j.s.B) t).core.val.color = (j.data (rootAt j e) t).core.val.color := by
    induction k with
    | zero => simp
    | succ k ih => exact Eq.trans (G.right_arm work Lt tH k (by omega)).2.2.1.2.2.2.1 (ih (by omega))
  have ey : y = rootAt j e+((m+1:ℕ):ℤ)*j.s.B := by rw [at']; unfold rootAt pt; push_cast; ring
  have ee : rootAt j e = Nineteen.place j.s e (j.s.Q-1) := by
    unfold rootAt pt Nineteen.place
    rw [show ((j.s.Q-1:ℕ):ℤ) = (j.s.Q:ℤ)-1 by omega]
  rw [ey,← ee]
  exact c (m+1) mK

/-- The left arm has the color of the first cell of its row. -/
theorem Rowpair.left_ink (G : Rowpair j x e r K lo S L H)
    (work : ∀ t, L ≤ t+4000000000*((j.s.Q*highN j.s:ℕ):Time) → t ≤ H → K+2 ≤ heightAt j r 0 t ∧ heightAt j r 0 t ≤ j.s.compute)
    (past : ∀ t, S ≤ t → t ≤ H → ∀ k < j.s.Q, j.s.compute+269*j.s.Q < heightAt j e k t)
    (Lt : L ≤ t) (tH : t ≤ H) (m : ℕ) (mK : m < K) (at' : y = r-((m:ℤ)+1)*j.s.B) :
    (j.data y t).core.val.color = (j.data (Nineteen.place j.s r 0) t).core.val.color := by
  have c (k) (kK : k ≤ K) : (j.data (r-(k:ℤ)*j.s.B) t).core.val.color = (j.data r t).core.val.color := by
    induction k with
    | zero => simp
    | succ k ih => exact Eq.trans (G.left_arm work past Lt tH k (by omega)).2.2.1.2.2.2.1 (ih (by omega))
  have ey : y = r-((m+1:ℕ):ℤ)*j.s.B := by rw [at']; push_cast; ring
  have ee : Nineteen.place j.s r 0 = r := by unfold Nineteen.place; push_cast; ring
  rw [ey,ee]
  exact c (m+1) mK

end
end Gacs.Paper.SteadyBirth
#print axioms Gacs.Paper.SteadyBirth.Rowpair.right_ink
#print axioms Gacs.Paper.SteadyBirth.Rowpair.left_ink
#print axioms Gacs.Paper.SteadyBirth.Rowpair.right_all
#print axioms Gacs.Paper.SteadyBirth.Rowpair.left_all
