module

public import Gacs.Paper.Frontier.WorkBandTimeJob

/-! §19.5. Past the Legalize prefix and up to reset, the real Visit issues either a data decode, an adjacency request or no request. Compute the exact age inside a data slot. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Cycle
open Stage.Pending Loading


open Caller.Field Loading Loading.Recheck
open Live.Parity.Height Live.Recover
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
    (b : Stretch j o lo hi pivot) (on : i < j.s.Q)


variable {d : ℕ}

theorem whichCall (s : Level) (i : ℕ) (r : Fin 3)
    (base : Wave.origin s r + Eval.unit s + Systematic.pre (localVisit s 0) r.val ≤ d)
    (hi : d < resetAge s r) :
    let v := localVisit s i
    let q := v.compute (Live.clock s d)
    q = Live.blank ∨
    (∃ side t, q = v.work (.adjacent side) true (.adjacency side) (.adjArgument side) t) ∨
    ∃ y, q = v.comp true (sourceRail y) (Slot.arg y.val) (d-slotOpen s r y) := by
  intro v q
  let C := (localVisit s 0).code
  let index := sincePrep s r d / C
  by_cases hit : ∃ y, index = (dataSlot y).val
  · obtain ⟨y,place⟩ := hit
    refine Or.inr (Or.inr ⟨y,?_⟩)
    have z := Nat.mod_add_div (sincePrep s r d) C
    have eq : C * (sincePrep s r d / C) = (dataSlot y).val*C :=
      (Nat.mul_comm _ _).trans (congrArg (· * C) place)
    rw [eq] at z
    have mod : sincePrep s r d % C = d-slotOpen s r y := by
      unfold sincePrep slotOpen C at *;omega
    exact (prepCall s i r y base hi place).trans (congrArg _ mod)
  have hz := fun y => (show index ≠ (dataSlot y).val from fun h => hit ⟨y,h⟩)
  have h0 : index ≠ 0 := hz 1
  have h1 : index ≠ 1 := hz 0
  have h3 : index ≠ 3 := hz 2
  have late : ¬ (r.val = 0 ∧ d-Wave.origin s r-Eval.unit s < 6*(localVisit s i).legalPeriod) := by
    rintro ⟨eq,h⟩
    rw [Systematic.pre,ite_eq_left eq] at base
    change d-Wave.origin s r-Eval.unit s < 6*(localVisit s 0).legalPeriod at h
    omega
  dsimp only [q,v]
  have go : (localVisit s i).compute (Live.clock s d) =
      (localVisit s i).prepare r.val (d-Wave.origin s r-Eval.unit s) :=
    visitPrep s i r (by omega) hi
  rw [go]
  simp only [Visit.prepare,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  rw [ite_eq_right late]
  have c : (localVisit s i).code = (localVisit s 0).code := rfl
  have l : (localVisit s i).legalPeriod = (localVisit s 0).legalPeriod := rfl
  rw [l,c]
  have idx : (d-Wave.origin s r-Eval.unit s-
      (if r.val = 0 then 6*(localVisit s 0).legalPeriod else 0)) / (localVisit s 0).code = index :=
    rfl
  rw [idx,ite_eq_right h0]
  by_cases full : 5 ≤ index
  · rw [ite_eq_left full]; exact Or.inl rfl
  have even : ∀ n : ℕ, n ≠ 0 → n ≠ 1 → n ≠ 3 → ¬5 ≤ n → ¬n%2 = 1 := by
    intro n _ _ _ _;omega
  rw [ite_eq_right full,ite_eq_right (even index h0 h1 h3 full)]
  exact Or.inr (Or.inl ⟨_,_,rfl⟩)
end Cycle

end
end Gacs.Paper.Frontier.WorkBand
