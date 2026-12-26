module

public import Gacs.Paper.Uniform.LiveParityTick

/-! §19.1. Outside the eighteen rechecks the only encoding calls before Process are the separate opinion and Rand banks. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section


open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open scoped Classical Template.Eval
namespace Warp
open Systematic
variable {v : Visit} {i j t n b k : ℕ}

def ordinary (q : Task) : Prop :=
  ∀ u, q.pending = some u → u.decode = true ∨
    ((u.scope = .result ∨ u.scope = .random) ∧
      (5 ≤ u.output.slot ∧ u.output.slot ≤ 7 ∨ u.output.slot = drawSlot))

theorem other (n : ℕ) (miss : ∀ h, ¬has v h n) : ordinary (v.compute (clock v.s n)) := by
  let c := clock v.s n
  let t := c.tick-c.unit
  have go : c.computing = true → v.s.compute ≤ n := by
    simp only [c,clock,decide_eq_true_eq]; tauto
  have at0 : c.computing = true → c.round = 0 → c.unit ≤ c.tick →
      n = v.s.compute + Eval.unit v.s + t := by
    intro e q g
    have l := go e
    have r := Nat.mod_add_div (n-v.s.compute) (v.s.compute/3)
    change (n-v.s.compute)/(v.s.compute/3) = 0 at q
    rw [q,Nat.mul_zero,add_zero] at r
    unfold t c clock at *; dsimp only at *; unfold Eval.unit Eval.span; omega
  change ordinary (v.compute c)
  unfold Visit.compute
  split
  · intro _ z; cases z
  next m =>
    have b : c.computing = true ∧ c.round < 3 := by simpa using m
    split
    · split
      · unfold Visit.flags
        dsimp only
        split_ifs <;> intro _ z <;> cases z <;> exact .inl rfl
      intro _ z; cases z
    next lo =>
      split
      · change ordinary (v.prepare c.round t)
        simp only [Visit.prepare,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
        split
        · next g =>
          have time := at0 b.1 g.1 (by omega)
          have six : t/v.legalPeriod < 6 := (Nat.div_lt_iff_lt_mul
            (by have := (costs v).2.2.1; unfold Systematic.span at *; unfold Visit.legalPeriod; omega)).2 g.2
          unfold Visit.legalize
          dsimp only
          split
          · intro _ z; cases z
          next hr =>
            split
            · intro _ z; cases z
            split
            · intro _ z; cases z; exact .inl rfl
            next ge =>
              let r := t%v.legalPeriod
              let x := v.gap+2*v.code
              let h : Index := (⟨_,six⟩,⟨r/x,by exact lt_of_not_ge hr⟩)
              exfalso
              apply miss h
              have a := Nat.mod_add_div t v.legalPeriod
              have d := Nat.mod_add_div r x
              rw [Nat.mul_comm] at a d
              have l : r%x < x := Nat.mod_lt _ (costs v).2.2.1
              change ¬ r%x < v.gap+v.code at ge
              change r + _ = t at a
              unfold has last first
              dsimp only [h,Systematic.span]
              unfold x at *
              omega
        · split <;> split
          all_goals try (intro _ z; cases z; exact .inl rfl)
          all_goals split
          all_goals first | (intro _ z; cases z) | (split <;> intro _ z <;> cases z <;> exact .inl rfl)
      split
      · intro _ z; cases z
        refine .inr ⟨.inl rfl,.inl ?_⟩
        simp only [whole,Track.slot,Slot.vote];omega
      split
      · intro _ z; cases z; exact .inr ⟨.inr rfl,.inr rfl⟩
      intro _ z; cases z


end Warp

end
end Gacs.Paper.Uniform.Live.Parity

