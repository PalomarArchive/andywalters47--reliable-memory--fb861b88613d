module

public import Gacs.Paper.Frontier.WorkBandSpareRails

/-! §19.5. Partition every actual call of one Legalize pass. A vote writes only in the final Q ages. The charge of each earlier check ends by the beginning of that interval. -/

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


open Live.Parity.Height Live.Recover
open scoped Control
variable {installed : Literal (Receiver.plan 305) 128} {g : Goal} {K : ℕ}
    (a : Assembly.Sized g K installed) {δ : ℝ} (j : Stage a.design δ)
    (b : Stretch j o lo hi pivot)

namespace Legal
variable {d : ℕ} {c : ℕ → ℕ → Time} {h : Fin 6} {u' : Fin 3}

def ballot (s : Level) (h : Fin 6) :=
  cycleAt s h + 3*Systematic.span (localVisit s 0)
def leave (s : Level) (h : Fin 6) := cycleAt s h + (localVisit s 0).legalPeriod

theorem spanEnd (s : Level) (h : Fin 6) :
    leave s h = ballot s h + s.Q := by
  rw [leave,ballot,add_assoc];rfl

theorem lastCheck (s : Level) (h : Fin 6) (v : Fin 3) :
    writeAge s h v + (localVisit s 0).code ≤ ballot s h := by
  let w := localVisit s 0
  have r := Nat.mul_le_mul_right (Systematic.span w) v.isLt
  rw [Nat.succ_mul] at r
  change cycleAt s h + v.val*Systematic.span w + w.gap + w.code + w.code ≤
    cycleAt s h + 3*Systematic.span w
  unfold Systematic.span at *
  omega

theorem relative {s : Level} (i : ℕ) (pay : 400000000 ≤ s.plan.R)
    (l : cycleAt s h ≤ d) (z : d < leave s h) :
    let w := localVisit s i
    w.compute (Live.clock s d) = w.legalize (bank h) (d-cycleAt s h) := by
  have p := during s i h pay (d:=d-cycleAt s h) (by unfold leave at z;omega)
  rw [Nat.add_sub_of_le l] at p
  exact p

theorem votes {s : Level} (i : ℕ) (pay : 400000000 ≤ s.plan.R)
    (l : ballot s h ≤ d) (z : d < leave s h) :
    (localVisit s i).compute (Live.clock s d) = tally (bank h) (Slot.check 0) := by
  have pos : 0 < Systematic.span (localVisit s 0) := (Systematic.costs _).2.2.1
  unfold ballot at l
  have ready : 3 ≤ (d-cycleAt s h)/Systematic.span (localVisit s 0) :=
    (Nat.le_div_iff_mul_le pos).mpr (by omega)
  rw [relative i pay (by omega) z,Visit.legalize]
  exact ite_eq_left ready

theorem checkCall {s : Level} (i : ℕ) (pay : 400000000 ≤ s.plan.R)
    (l : cycleAt s h ≤ d) (z : d < ballot s h) :
    let w := localVisit s i
    let q := w.compute (Live.clock s d)
    q = Live.blank ∨ (∃ t, q = w.comp true (bank h) Slot.decoded t) ∨
    ∃ v, q = w.comp false Slot.decoded (Slot.check v.val) (d-writeAge s h v) := by
  intro w q
  have high : d < leave s h := by rw [spanEnd];omega
  let n := d - cycleAt s h
  let u := Systematic.span w
  have pos : 0 < u := (Systematic.costs w).2.2.1
  have small : n/u < 3 := (Nat.div_lt_iff_lt_mul pos).mpr (by
    change d < cycleAt s h + 3*u at z;unfold n;omega)
  let v : Fin 3 := ⟨n/u,small⟩
  have eq : q = w.legalize (bank h) n := relative i pay l high
  rw [eq,Visit.legalize]
  unfold u Systematic.span at small
  rw [ite_eq_right (not_le.mpr small)]
  split
  · exact Or.inl rfl
  split
  · exact Or.inr (Or.inl ⟨_,rfl⟩)
  have cut : writeAge s h v = cycleAt s h + (n/u)*u + w.gap + w.code := rfl
  have shift : n%u - w.gap - w.code = d - writeAge s h v := by
    have a := Nat.mod_add_div n u
    rw [Nat.mul_comm u] at a
    rw [cut]
    unfold n at *;omega
  refine Or.inr (Or.inr ⟨v,?_⟩)
  exact congrArg (w.comp false Slot.decoded (Slot.check v.val)) shift

end Legal
end Cycle

end
end Gacs.Paper.Frontier.WorkBand
