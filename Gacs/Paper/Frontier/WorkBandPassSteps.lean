module

public import Gacs.Paper.Frontier.WorkBandPassAge

/-! §19.5. Each recheck reads a word, then writes a check block. This places the first slot of each pair, including its full quiet margins, before the appointed encoder call. -/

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

def startRead (s : Level) (h : Fin 6) (v : Fin 3) :=
  let w := localVisit s 0
  cycleAt s h + v.val*Systematic.span w + w.gap
def readAge (s : Level) (h : Fin 6) (v : Fin 3) :=
  startRead s h v + 2*s.Q
def writeAge (s : Level) (h : Fin 6) (v : Fin 3) :=
  Warp.first (localVisit s 0) (h,v)

theorem adjacent (s : Level) (h : Fin 6) (v : Fin 3) :
    writeAge s h v = startRead s h v + (localVisit s 0).code := rfl

theorem readVisit (s : Level) (i : ℤ) (h : Fin 6) (v : Fin 3)
    (room : 400000000 ≤ s.plan.R)
    (amount : d < (localVisit s 0).code) :
    let w := (⟨s,i,305⟩ : Live.Visit)
    w.compute (Live.clock s (startRead s h v + d)) = w.comp true (bank h) Slot.decoded d := by
  intro w
  let t := w.gap + d
  let j := v.val*Systematic.span w + t
  have less : t < Systematic.span w := by
    change d < w.code at amount;unfold t Systematic.span;omega
  have pos : 0 < Systematic.span w := by omega
  have bound : j < w.legalPeriod := by
    have u := Nat.mul_le_mul_right (Systematic.span w) v.isLt
    rw [Nat.succ_mul] at u
    change j < 3*Systematic.span w + s.Q
    unfold j;omega
  have slot : j / Systematic.span w = v.val := by
    rw [show j = t+v.val*Systematic.span w from Nat.add_comm _ _,
      Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt less,zero_add]
  have rem : j % Systematic.span w = t := by
    rw [show j = t+v.val*Systematic.span w from Nat.add_comm _ _,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt less]
  have date : startRead s h v + d = cycleAt s h + j := by
    change cycleAt s h + v.val*Systematic.span w + w.gap + d = _
    unfold j t;omega
  rw [date]
  refine (during s i h room (d:=j) bound).trans ?_
  change w.legalize (bank h) j = _
  change d < w.code at amount
  unfold Systematic.span at slot rem
  simp only [Visit.legalize,slot,rem,ite_eq_right (not_le.mpr v.isLt),
    ite_eq_right (show ¬ t < w.gap from not_lt.mpr (Nat.le_add_right _ _)),
    ite_eq_left (show t < w.gap+w.code from Nat.add_lt_add_left amount _),
    show t-w.gap=d from Nat.add_sub_cancel_left _ _]

end Legal
end Cycle

end
end Gacs.Paper.Frontier.WorkBand
