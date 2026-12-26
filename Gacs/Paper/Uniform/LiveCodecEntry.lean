module

public import Gacs.Paper.Uniform.LiveEntryMove

/-! §19.1. The wide counterpart of the narrow legalizing checks. Only their information projection collapses to an instantaneous copy. The raw work clock and genuine parity columns remain visible throughout. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


namespace Recover
open Parity Parity.Pulse Parity.Pulse.BusRun Repair

variable {r z₀ : ℕ} {y : Wave.Triple s}

theorem seen (room : Slot.boxes ≤ mailCount s) (j : Fin (Seed.width s)) (h : real k)
    (t : ℕ) :
    thread v d x z₀ j t k = BusRun.bank v d x (.wide j) t z₀ k := by
  have a : k / 2 < 30 := by unfold real at h;omega
  have e : Live.low (k / 2) = k := by
    simp only [Live.low,Slot.box,Bool.toNat_false];unfold real at h;omega
  rw [thread,pinsAt,ite_eq_left h,Repair.observed _ _ _ _ _ room a,BusRun.bank,board,
    dite_eq_left (show k < mailCount s from e ▸ (lower room a).isLt)]
  exact congrArg (fun u => d.array v (x+z₀) t (mailAt u) j) (Fin.ext e)

theorem counted (md : p.mode = .guarded) (setup : p.setup = 305) (codec : p.codec = Syntax.program)
    (fund : Funded v (task y)) (cap : Slot.boxes ≤ mailCount s) (ok : Height.Scale s.plan r)
    (root : Turn.seat s.next x = 0) (b : z₀ < s.next.Q) (j : Fin (Seed.width s)) :
    Warp.checked (visitAt p s z₀) (thread v d x z₀ j) := by
  intro h k wk
  have req := Warp.opening (V:=v) (D:=d) md fund.ready setup root h
  have l : Slot.check h.2.val < 30 := by unfold Slot.check;omega
  have ell : Warp.last (visitAt p s z₀) h = Warp.turns p s h + Pulse.fee s.next := by
    unfold Warp.last Warp.turns Warp.first
    congr 1
    unfold visitAt;rw [setup];rfl
  have lo : day (visitAt p s z₀) (Warp.first (visitAt p s z₀) h) =
      date s.next z₀ (Warp.turns p s h) := rfl
  have hi : day (visitAt p s z₀) (Warp.last (visitAt p s z₀) h) =
      date s.next z₀ (Warp.turns p s h+Pulse.fee s.next) := by rw [ell];rfl
  rw [hi,lo,Systematic.transfer]
  by_cases eq : k = 38+2*h.2.val
  · rw [ite_eq_left eq,seen cap _ (by unfold real;omega),seen cap _ (by unfold real;decide),eq,
      show 38+2*h.2.val = Live.low (Slot.check h.2.val) by simp [Live.low,Slot.check,Slot.box];omega]
    exact Warp.checkLow fund cap ok codec (by decide : Slot.decoded < 30) l req b (.wide j)
  rw [ite_eq_right eq]
  by_cases active : real k
  · rw [seen cap _ active,seen cap _ active]
    exact Warp.checkKept fund cap ok codec l req b (.wide j) wk.1
      (Warp.keepAway (g:=True) h.2.isLt wk.1 (Or.inr ⟨active.2,trivial⟩) eq)
      (fun _ _ => active.1.trans (by decide))
  simp only [thread,pinsAt,ite_eq_right active]

theorem complete (h : Colonies v d) {root : Turn.seat s.next x = 0} (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (setup : p.setup = 305) (codec : p.codec = Syntax.program)
    (cap : Slot.boxes ≤ mailCount s) (ok : Height.Scale s.plan r)
    (addr : Wave.inside s.next i) (j : Fin (Seed.width s)) :
    Flow (visitAt p s i) (Warp.view (visitAt p s i) (thread v d x i j)) := by
  have u := addr.1
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le u
  refine Warp.flow reads.cost.ready addr ?_
    (counted md setup codec reads.cost cap ok root (Int.ofNat_lt.mp addr.2) j) ?_
  · intro t a e f
    change t < 132*s.next.process at e
    exact projectCall h reads md (.inr ⟨codec,setup,r,ok⟩) cap addr a (by unfold date;omega)
      (.inr f) j
  intro t _ _ side
  have n : ¬real (Ribbon.adj side) := by cases side <;> unfold real Ribbon.adj <;> decide
  simp only [Systematic.shifted,thread,pinsAt,ite_eq_right n]

end Recover


end
end Gacs.Paper.Uniform.Live.Systematic

