module

public import Gacs.Paper.Frontier.BankSchedule

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 1100000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi t v q : Time}
    {i k pivot : ℕ} {r : Fin 3}

open Loading.Serving Pulse Pulse.BusRun
open scoped Control
variable (b : Stretch j o lo hi pivot)
variable {d e n u z l : ℕ}
open Parity.Height Cycle.Deposit

variable {s : Level} {c : Option (Fin 3)}

theorem slotBound (c : Option (Fin 3)) : slot c < 30 ∨ slot c = drawSlot := by
  cases c with
  | some r => exact .inl (show 5 + r.val < 30 by omega)
  | none => exact .inr rfl

theorem writer {y : Need} (x : Syntax.header y)
    (dst : y.output.slot < 30 ∨ y.output.slot = drawSlot) (write : y.decode = false) :
    (Recover.Receiver.program y).narrow = Syntax.narrowHeader y := by
  have num : y.scope.number ≠ 7 ∧ y.scope.number ≠ 3 ∧ y.scope.number ≠ 4 := by
    unfold Syntax.header at x;omega
  have no : ¬ Syntax.preserve y := by
    unfold Syntax.preserve Slot.inner
    have : drawSlot = 55 := rfl
    simp only [write,Bool.false_eq_true,Bool.toNat_true,Bool.toNat_false,false_or]
    omega
  rw [Recover.Receiver.off num.1 (fun h => Bool.false_ne_true (write.symm.trans h.2.1))
    num.2.1 num.2.2]
  change Syntax.narrow y = _
  rw [Syntax.narrow,ite_eq_right no,ite_eq_left x]

theorem issued (s : Level) (c : Option (Fin 3)) (t i : ℕ) :
    order (some (command s i t c)) =
      Syntax.execute (Header.atLevel s (slot c)) (Live.low (slot c)) t i
        (Syntax.prepareNarrow (command s i t c)) := by
  have x : Syntax.header (command s i t c) := by
    cases c
    · exact .inr (.inr rfl)
    exact .inr (.inl rfl)
  have bound : (command s i t c).output.slot = slot c := by cases c <;> rfl
  have y := writer x (bound.symm ▸ slotBound c : (command s i t c).output.slot < 30 ∨
    (command s i t c).output.slot = drawSlot) (by cases c <;> rfl)
  rw [order,y,Syntax.narrowHeader]
  have addr : (command s i t c).addr.toNat = i := by cases c <;> exact Int.toNat_natCast _
  rw [addr];cases c <;> rfl

include b
theorem mounted (c : Option (Fin 3)) :
    runs a j o lo hi (start j.s c) (start j.s c+Pulse.fee j.s)
      (accepts a j (start j.s c) (slot c) (prep j.s c)) := by
  intro i on q v l h call first last
  have p := paid j.s b.room c
  have := (stages j.s).1
  have y := early a j b on l h call (p.1.trans first) (by omega)
    (tick _ b.room i c first last)
  rw [issued] at y
  exact y

theorem preparedCall (c : Option (Fin 3)) (on : i < j.s.Q) (l : lo < q) (h : v ≤ hi)
    (call : PhysicalRead j.A (point j o i) q v)
    (first : start j.s c ≤ heightAt j o i q) (last : heightAt j o i q < start j.s c+2*j.s.Q) :
    EffectAt a j o i q v (prep j.s c (heightAt j o i q) i) := by
  have about : 2*j.s.Q ≤ Pulse.fee j.s := by simp only [Pulse.fee,Visit.code];omega
  have m := mounted a j b c i on q v l h call first (by omega)
  rw [accepts,Syntax.execute,show (Header.atLevel j.s (slot c)).N = j.s.Q from rfl,ite_eq_left (show heightAt j o i q-start j.s c < 2*j.s.Q by omega)] at m
  exact m

theorem wrote {f : ℕ → Bool} (data : staged a j o lo hi (start j.s c) f) :
    stripe a j (slot c) (row a j o lo hi (start j.s c+Pulse.fee j.s)) =
      (packet a j).code.encode (group a j f) := by
  have p := paid j.s b.room c
  have z := Crossing.relative j.s
  exact encoded a j b (slotBound c) p.1 (by omega) (mounted a j b c) data

end
end Gacs.Paper.Frontier.WorkBand.Banks
