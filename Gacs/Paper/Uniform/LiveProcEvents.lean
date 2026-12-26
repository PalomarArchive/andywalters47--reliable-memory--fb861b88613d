module

public import Gacs.Paper.Uniform.LiveProcEdit

/-! §19.11. Classify every actual task in the three
work passes by its entire effect on the seven selected bits.
Only the local age and pass number determine this projection. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve
open scoped Classical
noncomputable section

namespace Proc


open Twenty

inductive Event where
  | idle | mark | load | store (round : ℕ) | commit
  deriving DecidableEq

def effect : Event → Thread → Thread
  | .idle => id
  | .mark => mark
  | .load => Systematic.transfer 108 50
  | .store r => Systematic.transfer 50 (10+2*r)
  | .commit => voted

variable (v : Visit)

def loadAt := v.gap + v.s.Q + 3*v.code
def storeAt := v.gap + 81*v.s.Q + 8*v.code + v.drawers

def phase (r k : ℕ) : Event :=
  if k < v.gap then .idle
  else if k < v.gap + v.s.Q then .mark
  else if k < loadAt v then .idle
  else if k < loadAt v + v.code then .load
  else if k < storeAt v then .idle
  else .store r

def roundAt (k : ℕ) : Event :=
  if k < 3*v.passCost then phase v (k/v.passCost) (k%v.passCost)
  else if 3*v.passCost + v.gap ≤ k ∧ k < 3*v.passCost + v.gap + v.s.Q then .commit
  else .idle

def event (k : ℕ) : Event :=
  if k < v.refreshCost then .idle else roundAt v (k-v.refreshCost)

theorem codePos : 0 < v.code := by
  have := (stages v.s).1
  unfold Visit.code
  exact Nat.mul_pos (by omega) (by omega)

private theorem ignored (a b n : ℕ) (lo : 1 ≤ a) (hi : a ≤ 3) (k : b < 4) :
    acts (v.comp true a (Slot.arg b) n) id := by
  have e : Ribbon.stored (2*a) = true := by
    apply decide_eq_true;left;unfold Slot.boxes;omega
  intro adv s z o u h j g
  refine (copied v true a (Slot.arg b) n e adv s z o u h j g).trans ?_
  have diff : j ≠ 2*Slot.arg b := by
    rcases g with f|f|f|⟨i,f⟩ <;>
      simp only [saved,Slot.arg,randOut,drawSlot,Slot.work,low,Slot.box,Slot.vote,
        Bool.toNat_false,resultSlot,Slot.plUpdate] at * <;> omega
  rw [Systematic.transfer,ite_eq_right diff];rfl

variable {n w : ℕ} (c : Command v.s n w) (r k : ℕ)

set_option maxHeartbeats 900000 in
theorem pass : acts (v.pass c r k) (effect (phase v r k)) := by
  rw [Visit.pass,phase]
  split
  · exact rest
  split
  · exact markWrites
  have p := codePos v
  have q := (stages v.s).1
  dsimp only
  unfold loadAt storeAt
  split
  · rename_i l
    let a := (k-v.gap-v.s.Q)/v.code
    have f : a < 4 := (Nat.div_lt_iff_lt_mul p).mpr l
    split
    · rename_i is
      have y : 3 ≤ a := (show a = 3 from eq_of_beq is).ge
      have m := (Nat.le_div_iff_mul_le p).mp y
      rw [ite_eq_right (by omega),ite_eq_left (by omega)]
      exact copied v true markedSlot resultSlot _ (by decide)
    rename_i off
    have less : a < 3 := by have e : a ≠ 3 := fun h => off (beq_iff_eq.mpr h);omega
    have := (Nat.div_lt_iff_lt_mul p).mp less
    rw [ite_eq_left (show k < v.gap+v.s.Q+3*v.code by omega)]
    apply ignored
    · split
      · decide
      unfold Slot.retrieved; exact Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_right _ _)
    · split
      · decide
      exact (show ∀ b, Slot.retrieved b ≤ 3 by intro b;cases b <;> decide) _
    exact f
  rw [ite_eq_right (show ¬ k < v.gap+v.s.Q+3*v.code by omega),
    ite_eq_right (show ¬ k < v.gap+v.s.Q+3*v.code+v.code by omega)]
  split
  · rw [ite_eq_left (show k < v.gap+81*v.s.Q+8*v.code+v.drawers by omega)]; apply prepareLoad
  split
  · rw [ite_eq_left (show k < v.gap+81*v.s.Q+8*v.code+v.drawers by omega)]; apply fill
  split
  · rw [ite_eq_left (by omega)]; apply read
  rw [ite_eq_right (by omega)]
  have eq : 10+2*r = 2 * Slot.vote r := by unfold Slot.vote; omega
  change acts _ (Systematic.transfer 50 (10+2*r))
  rw [eq]
  exact copied v false resultSlot _ _ (by decide)

theorem after : acts (v.after c k) (effect (roundAt v k)) := by
  rw [Visit.after,roundAt]
  split
  · apply pass
  dsimp only
  split
  · rw [ite_eq_right (by omega)];exact rest
  split
  · rw [ite_eq_left (by omega)];apply commitWrites
  rw [ite_eq_right (show ¬ (3*v.passCost + v.gap ≤ k ∧ k < 3*v.passCost + v.gap + v.s.Q) by omega)]
  split
  · exact rest
  split
  · apply restored
  apply exported

end Proc

end
end Gacs.Paper.Uniform.Live.Systematic
