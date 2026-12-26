module

public import Gacs.Paper.Uniform.LiveExecuted

/-! §19.5. Actual source dates used by the result encoder.
Each address starts at its own physical call. Its complete
window lies in the interval where the common interpreter
has finished at every output address. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Template Access
open scoped Classical Template.Eval
noncomputable section

variable (s : Level) (r : Fin 3) (i : ℤ) (k t : ℕ)

def due := origin s r + 3*Eval.unit s + 2 + k
def window := count s i t = due s r k

theorem during (a : inside s i) (h : window s r i k t) (size : 2+k+s.Q ≤ Eval.unit s) :
    paidAt s r ≤ t ∧ t < nextRound s r := by
  have d := sides s i a
  have z : 4*Eval.unit s ≤ Eval.span s := by unfold Eval.unit; omega
  have l := (stages s).1
  unfold window due count at h
  unfold paidAt nextRound
  omega

theorem issued (addr : ℤ) (aux C u : ℕ) (x : Face) (m : x.member = true)
    (atAge : x.age = due s r k)
    (space : 2+k+s.Q ≤ Eval.unit s) (len : k < (C+42)*s.Q) :
    ((⟨s,addr,C⟩ : Visit).issue aux x u).pending =
      some ⟨s,addr,k,.result,false,.cpt,whole (Slot.vote r.val)⟩ := by
  have g : origin s r ≤ x.age := by rw [atAge,due]; omega
  have y : x.age < origin s r + Eval.span s := by
    have z : 4*Eval.unit s ≤ Eval.span s := by unfold Eval.unit; omega
    have l := (stages s).1
    rw [atAge,due]; omega
  have f := active s addr r (t := date s addr x.age) (by rw [date_count]; exact g)
    (by rw [date_count]; exact y)
  rw [offset,date_count] at f
  let c := clock s x.age
  have ok : c.computing = true := decide_eq_true ⟨f.1,f.2.1⟩
  have rd : c.round = r.val := f.2.2.2
  have tc : c.tick = 3*Eval.unit s+2+k := f.2.2.1.trans (by rw [atAge,due]; omega)
  have e : c.unit = Eval.unit s := rfl
  have step : ¬(s.process ≤ x.age ∧ x.age < s.growing) := by omega
  have less : ¬3 ≤ r.val := by omega
  rw [Visit.issue,ite_eq_right step,ite_eq_left m]
  change ((⟨s,addr,C⟩ : Visit).compute c).pending = _
  rw [Visit.compute,ok,rd,decide_eq_false less]
  simp only [Bool.not_true,Bool.false_or,Bool.false_eq_true,↓reduceIte,tc,e]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by
    change _ ∧ _ < _ + ((C+42)*s.Q); omega)]
  rw [Nat.add_sub_cancel_left]
  rfl

end
end Gacs.Paper.Uniform.Live.Desk.Wave

