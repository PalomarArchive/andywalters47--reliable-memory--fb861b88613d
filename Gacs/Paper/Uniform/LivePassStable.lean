module

public import Gacs.Paper.Uniform.LiveArguments

/-! §19.5. Every local wire stays correct from the end of the
last preparation action through each physical load call. The first
round's legalization also justifies the inputs of the second round. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval

variable {v : Visit} {x : ℕ → Thread} {r : Fin 3}

def settled (v : Visit) (r : Fin 3) := Eval.unit v.s+(pre v r.val+5*v.code)

private theorem asJob (v : Visit) (r : Fin 3) (a : ℕ)
    (lo : Wave.origin v.s r ≤ a) (hi : a < Wave.origin v.s r + Eval.span v.s) :
    perform v (clock v.s a) = job v r.val (a - Wave.origin v.s r) := by
  let k := a - Wave.origin v.s r
  have val := Wave.active v.s v.addr r (t := day v a)
    (by rw [day,date_count]; exact lo) (by rw [day,date_count]; exact hi)
  rw [Wave.offset,day,date_count] at val
  obtain ⟨lu,hu,rem,div⟩ := val
  change (a-v.s.compute)%(v.s.compute/3) = k at rem
  change (a-v.s.compute)/(v.s.compute/3) = r.val at div
  simp only [perform,clock,lu,hu,true_and,decide_true,div,rem,r.isLt,job]
  rfl

theorem untouched (v : Visit) (r : Fin 3) (k : ℕ) (h : settled v r ≤ k) :
    job v r.val k = id := by
  unfold settled at h
  rw [job]
  split
  · have g : 5 ≤ (k - Eval.unit v.s - pre v r.val)/v.code :=
      (Nat.le_div_iff_mul_le (costs v).2.1).mpr (by omega)
    rw [setup,ite_eq_right (by omega)]
    unfold stage
    split_ifs <;> first | rfl | omega
  rfl

namespace Flow
variable (z : Flow v x)
include z

theorem margin (r : Fin 3) :
    settled v r + 4*v.s.Q ≤ Desk.begin v.s ∧ Desk.begin v.s + v.s.Q < Eval.span v.s := by
  have d : 4*Eval.unit v.s ≤ Eval.span v.s := by unfold Eval.unit; omega
  have l := (stages v.s).1
  have p : 6*v.legalPeriod+5*v.code+6*v.s.Q ≤ Eval.unit v.s := (v.phase z.paid).1
  have q : pre v r.val ≤ 6*v.legalPeriod := by unfold pre; split <;> omega
  unfold settled Desk.begin
  omega

theorem before (h : r.val < 2) :
    kept (sampleAt v x r 0) (preparing v x r 0) := by
  have q : 6*v.legalPeriod+5*v.code+6*v.s.Q ≤ Eval.unit v.s := (v.phase z.paid).1
  have p := (costs v).2.1
  have k : runs id (sampleAt v x r 0) (sampleAt v x r (Eval.unit v.s)) := by
    apply z.rounds h (by unfold Eval.unit; omega) (by omega) _ same
    intro a _ l
    rw [job,ite_eq_right (by omega)]
  simpa only [preparing,Nat.add_zero] using runs.initial k

theorem after (h : r.val < 2) :
    kept (placed v x r 5) (sampleAt v x r (Eval.span v.s)) := by
  obtain ⟨s,t⟩ := z.margin r
  have k : runs id (sampleAt v x r (settled v r)) (sampleAt v x r (Eval.span v.s)) := by
    apply z.rounds h le_rfl (by omega) _ same
    exact fun n e _ => untouched v r n e
  exact runs.initial k

theorem entry0 : kept (shifted v x v.s.compute) (placed v x 0 0) := by
  have a := z.before (r := 0) (by decide)
  have c := legalized v z.first
  have left : sampleAt v x 0 0 = shifted v x v.s.compute := by
    simp [sampleAt,Wave.origin]
  have right : placed v x 0 0 = preparing v x 0 (6*v.legalPeriod) := by simp [placed,pre]
  rw [← left,right]
  exact a.trans c

theorem entry1 : kept (shifted v x v.s.compute) (placed v x 1 0) := by
  have a := (z.argument (r := 0) (by decide) z.entry0).2
  have b := z.after (r := 0) (by decide)
  have c := z.before (r := 1) (by decide)
  have next : sampleAt v x 0 (Eval.span v.s) = sampleAt v x 1 0 := by
    simp [sampleAt,Wave.origin]
  have right : placed v x 1 0 = preparing v x 1 0 := by
    simp [placed,pre]
  rw [next] at b
  rw [right]
  exact (a.trans b).trans c

theorem connected (h : r.val < 2) {t : ℕ}
    (l : Wave.base v.s r ≤ Wave.count v.s v.addr t)
    (u : Wave.count v.s v.addr t < Wave.base v.s r + v.s.Q) :
    Wired (shifted v x v.s.compute) (x t) := by
  have init : kept (shifted v x v.s.compute) (placed v x r 0) := by
    have options : r = 0 ∨ r = 1 := by omega
    rcases options with rfl|rfl
    · exact z.entry0
    exact z.entry1
  apply (z.argument h init).1.next
  have g := z.room h
  have m := sides _ _ z.located
  obtain ⟨w,b⟩ := z.margin r
  have p := (stages v.s).1
  let start := Wave.origin v.s r + settled v r
  have lo : day v start < t ∧ t < day v (Wave.origin v.s r + Eval.span v.s) := by
    unfold Wave.base Wave.count at l u; unfold day date start; omega
  have head : v.s.compute ≤ Wave.origin v.s r := Nat.le_add_right _ _
  apply cycle (b := x) lo.1 _ _ same
  · intro _ _ _; exact fun _ => by
      have y (i : ℕ) (t₀ : day v start ≤ i) (t₁ : i ≤ t) := z.stable i
        (by unfold day date start at *; omega) (by unfold day date at lo; omega)
      exact (y _ le_rfl lo.1.le _).symm.trans (y _ (by assumption) (by omega) _)
  intro j a y
  have k : start ≤ Wave.count v.s v.addr j ∧ Wave.count v.s v.addr j < Wave.origin v.s r + Eval.span v.s := by
    unfold day date at a lo; unfold Wave.count; omega
  have step := z.calls j (head.trans (by unfold start at k; omega)) (by unfold day date at lo; omega)
  have l₀ : Wave.origin v.s r ≤ Wave.count v.s v.addr j := by unfold start at k; omega
  rw [asJob _ _ _ l₀ k.2,untouched v r _ (by unfold start at k; omega)] at step
  exact step
end Flow

end
end Gacs.Paper.Uniform.Live.Systematic
