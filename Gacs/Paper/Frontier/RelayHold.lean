module

public import Gacs.Paper.Frontier.WorkBandPlaces
public import Gacs.Paper.Frontier.WorkBandPinOrder

/-! Once an adjacency job ends, a later adjacency job before reset
is necessarily the other side and leaves this argument alone. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

def portSlot (side : Bool) : Fin 5 := if side then 4 else 2

theorem afterPort {c : Live.Visit} {r : Fin 3} {d : ℕ} {side : Bool}
    (after : copyEnd c r (portSlot side) ≤ d) (last : d < resetAge c.s r) :
    avoids (c.compute (Live.clock c.s d)) (dst (portSlot side)) := by
  let z := portSlot side
  have lo : Wave.origin c.s r ≤ d := by unfold copyEnd at after; omega
  have hi : d < Wave.origin c.s r + Eval.span c.s := by
    unfold resetAge Eval.unit at last;omega
  have val := Wave.active c.s c.addr r (t := Systematic.day c d)
    (by rw [Systematic.day,Wave.date_count];exact lo)
    (by rw [Systematic.day,Wave.date_count];exact hi)
  rw [Wave.offset,Systematic.day,Wave.date_count] at val
  obtain ⟨lu,hu,rem,div⟩ := val
  have tick : (Live.clock c.s d).tick = d-Wave.origin c.s r := rem
  have rd : (Live.clock c.s d).round = r.val := div
  have un : (Live.clock c.s d).unit = Eval.unit c.s := rfl
  have computing : (Live.clock c.s d).computing = true := decide_eq_true ⟨lu,hu⟩
  have lower : Wave.origin c.s r + Eval.unit c.s + Systematic.pre c r.val +
      (z.val+1)*c.code ≤ d := after
  have prior : ¬ (r.val = 0 ∧ d-Wave.origin c.s r-Eval.unit c.s < 6*c.legalPeriod) := by
    rintro ⟨e,h⟩;rw [Systematic.pre,ite_eq_left e] at lower;omega
  unfold resetAge at last
  rw [Visit.compute,computing,rd,tick,un,ite_eq_right (by simp [r.isLt]),
    ite_eq_right (by omega),ite_eq_left (by omega),Visit.prepare]
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,prior,ite_false]
  have idx : z.val+1 ≤ (d-Wave.origin c.s r-Eval.unit c.s-Systematic.pre c r.val)/c.code :=
    (Nat.le_div_iff_mul_le (Systematic.costs c).2.1).mpr (by omega)
  unfold Systematic.pre at idx
  generalize (d-Wave.origin c.s r-Eval.unit c.s-(if r.val=0 then 6*c.legalPeriod else 0))/c.code = a at idx ⊢
  rw [ite_eq_right (by omega)]
  split
  · intro u h;cases h
  next e =>
    have h : side = false ∧ 3 ≤ a := by
      cases side <;> simp [z,portSlot] at idx ⊢ <;> omega
    rw [h.1,decide_eq_true h.2]
    split
    · intro u he;cases he;intro b hb;cases hb
    intro u he;cases he;intro b hb;cases hb
    change (133:ℕ) ≠ 134 ∧ (133:ℕ) ≠ 134
    decide
end
end Gacs.Paper.Frontier.WorkBand.Loading