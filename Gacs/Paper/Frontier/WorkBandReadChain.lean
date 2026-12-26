module

public import Gacs.Paper.Frontier.WorkBandStillInputs

/-! §19.5. Between a pitch’s first Compute observation and each argument job the raw symbols may change. Their decoded word is preserved through all six Legalize votes and through all later registered work. -/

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

theorem beforeReader (s : Level) (r y : Fin 3) (room : 400000000 ≤ s.plan.R) :
    Warp.ready (localVisit s 0) ≤ jobBegin s r y := by
  let v := localVisit s 0
  have high : 6*v.legalPeriod + 5*v.code + 6*s.Q ≤ Eval.unit s := (v.phase
    (Loading.paid (s:=s) 0 room)).1
  have u : Eval.unit s ≤ Eval.span s := Nat.div_le_self _ _
  change s.compute + (Eval.unit s + 6*v.legalPeriod) ≤
    s.compute + r.val * Eval.span s + Eval.unit s + Systematic.pre v r.val +
      (dataSlot y).val*v.code + 2*s.Q
  rw [Systematic.pre]
  split
  · omega
  next z =>
    have := Nat.le_mul_of_pos_left (Eval.span s) (show 0 < r.val by omega)
    omega

theorem smallRail (y : Fin 3) (lane : Bool) : Slot.box (sourceRail y) lane < 8 := by
  fin_cases y <;> cases lane <;> decide

variable (obs : Serving.Dates j o lo hi c)
include b obs

theorem fromEntry (y : Fin 3) :
    Ribbon.readBand (a.headerWidth j.n) (sourceRail y) (Serving.snap j o c (enter j.s)) =
    Ribbon.readBand (a.headerWidth j.n) (sourceRail y) (Serving.snap j o c j.s.compute) := by
  have early : enter j.s < j.s.process := by
    have := (interval j.s 0 b.room).2.2.1
    simp only [resetAge,Wave.origin,Fin.val_zero,zero_mul,add_zero] at this
    unfold enter;omega
  apply Ribbon.shifted (s:=j.s)
  refine wordHeld a j (Serving.fullDeck b) obs (sourceFit y) le_rfl early.le (Nat.le_add_right _ _) ?_
  intro i site lane
  refine heldAt a j (Serving.fullDeck b) site (Or.inl (railLow (sourceFit y) lane)) le_rfl early ?_
  intro d l u
  exact setsOfSilent (entrySilent _ _ l u (by
    have : Slot.box (sourceRail y) lane < 8 := by fin_cases y <;> cases lane <;> decide
    omega))

theorem prior (r y : Fin 3) :
    Ribbon.readBand (a.headerWidth j.n) (sourceRail y)
        (Serving.snap j o c (jobBegin j.s r y)) =
      Ribbon.readBand (a.headerWidth j.n) (sourceRail y) (Serving.snap j o c j.s.compute) := by
  have order := beforeReader j.s r y b.room
  have upper := (slotWindow a j (Serving.fullDeck b) r y).stop
  have endAt := lt_of_le_of_lt (Nat.le_add_right _ _) upper
  have left : j.s.compute ≤ Warp.ready (localVisit j.s 0) := Nat.le_add_right _ _
  have slot : Serving.Deck j o lo hi pivot (enter j.s) :=
    ⟨b.strip,b.room,b.time,fun {_} on => ((Serving.fullDeck b).small on).trans_le (Nat.le_add_right _ _),
      fun {_ _} on l h done => b.heated on l h ((Nat.le_add_right _ _).trans done)⟩
  have slice : Serving.Bounded j o lo hi c (enter j.s) (Warp.ready (localVisit j.s 0)) := by
    have later := dates j.s 0 b.room
    constructor
    intro i on u lo hi
    apply obs.cut i on
    · exact (Nat.le_add_right _ _).trans lo
    exact hi.trans (later.2.2.1.le.trans ((Nat.le_add_right _ _).trans later.2.2.2.le))
  refine Eq.trans ?_ ((afterLegalize a j slot slice y).trans (fromEntry a j b obs y))
  apply Ribbon.shifted (s:=j.s)
  refine wordHeld a j (Serving.fullDeck b) obs (sourceFit y) left endAt.le order ?_
  intro i site lane
  refine heldAt a j (Serving.fullDeck b) site (Or.inl (railLow (sourceFit y) lane)) left endAt ?_
  exact fun _ l _ => setsOfSilent (stableAfter a j site (smallRail y lane) l)

end Legal
end Cycle

end
end Gacs.Paper.Frontier.WorkBand

