module

public import Gacs.Paper.Uniform.LiveCheckWire

/-! §19.1. Three completed copies justify the actual majority
write in each legalization pass. Both neighbors and the central
word therefore survive the six passes at their physical dates. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval

variable (v : Visit) {b : ℕ} {x : ℕ → Thread}

theorem passes : v.legalPeriod = 3*span v + v.s.Q := rfl

private theorem launched (p : ScheduleAt x v.legalPeriod (phase v b))
    (l : 1 ≤ b) (u : b ≤ 3) (n : ℕ) (m : n ≤ 3) :
    copies b n (x 0) (x (n*span v)) := by
  induction n with
  | zero =>
    rw [zero_mul]; exact ⟨kept.refl _,fun _ g => by omega⟩
  | succ i ih =>
    have g : i < 3 := m
    obtain ⟨old,ready⟩ := ih g.le
    have times : i*span v+span v ≤ v.legalPeriod := by
      have w := Nat.mul_le_mul_right (span v) m
      rw [passes]; rw [Nat.succ_mul] at w; omega
    have setup : ScheduleAt (fun t => x (i*span v+t)) (span v) (encodeCheck v b i) := by
      apply p.inside times
      intro k r
      have z := (costs v).2.2.1
      rw [phase,add_comm (i*span v),Nat.mul_comm i (span v),Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt r,Nat.add_mul_div_left _ _ z,Nat.div_eq_of_lt r,zero_add,
        ite_eq_right (not_le.mpr g)]
      rfl
    obtain ⟨held,one,past⟩ := written v g l u setup
    simp only [Nat.add_zero] at held one past
    rw [Nat.succ_mul]
    refine ⟨old.trans held,?_⟩
    intro j hit
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hit) with prev|rfl
    · exact (past j prev).trans (ready j prev)
    exact one.trans (old b l u)

theorem legalPass (p : ScheduleAt x v.legalPeriod (phase v b))
    (l : 1 ≤ b) (u : b ≤ 3) : kept (x 0) (x v.legalPeriod) := by
  obtain ⟨first,all⟩ := launched v p l u 3 le_rfl
  have tallied : runs (tallyInto b) (x (3*span v)) (x v.legalPeriod) := by
    have a := (stages v.s).1
    apply p le_rfl (by rw [passes]; omega) _ (counting u)
    intro n y _
    have k := (Nat.le_div_iff_mul_le (costs v).2.2.1).mpr y
    rw [phase,ite_eq_left k]
  intro i a c
  rw [tallied _ (needSource a c),tallyInto]
  split
  · rename_i e
    have := show i = b by omega
    subst i
    rw [show 38 = 38+2*0 by rfl,all 0 (by decide),
        show 40 = 38+2*1 by rfl,all 1 (by decide),
        show 42 = 38+2*2 by rfl,all 2 (by decide)]
    cases x 0 (2*b) <;> rfl
  exact first i a c

theorem legalized (p : ScheduleAt x (6*v.legalPeriod) (setup v 0)) :
    kept (x 0) (x (6*v.legalPeriod)) := by
  suffices ∀ n ≤ 6, kept (x 0) (x (n*v.legalPeriod)) from this 6 le_rfl
  intro n
  induction n with
  | zero => intro; rw [zero_mul]; exact kept.refl _
  | succ i ih =>
    intro g
    have time := Nat.mul_le_mul_right v.legalPeriod g
    rw [Nat.succ_mul] at time ⊢
    have per : ScheduleAt (fun k => x (i*v.legalPeriod+k)) v.legalPeriod
        (phase v (firstSource (i/2))) := by
      apply p.inside time
      intro k y
      have z := (costs v).2.2.2
      have e : 2*v.legalPeriod = v.legalPeriod*2 := Nat.mul_comm _ _
      have m : i*v.legalPeriod+k < pre v 0 := by simp only [pre,ite_true]; omega
      rw [setup,ite_eq_left m,e,← Nat.div_div_eq_div_mul,add_comm (i*v.legalPeriod),
        Nat.mul_comm i v.legalPeriod,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt y,
        Nat.add_mul_div_left _ _ z,Nat.div_eq_of_lt y,zero_add]
    have w := legalPass v per (source_limits _).1 (source_limits _).2
    rw [Nat.add_zero] at w
    exact (ih (by omega)).trans w

end
end Gacs.Paper.Uniform.Live.Systematic
