module

public import Estuary23.RangeJobs

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Legal
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Live.Parity.Height Live.Recover
open WorkBand.Loading
open scoped Classical Template.Eval
noncomputable section
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi : Time} {pivot : ℕ}
    (b : Serving.Deck j o lo hi pivot j.s.compute)
    {c : ℕ → ℕ → Time} (obs : Serving.Dates j o lo hi c)
include b obs

theorem fromDeck (y : Fin 3) :
    Ribbon.readBand (a.headerWidth j.n) (sourceRail y) (Serving.snap j o c (enter j.s)) =
    Ribbon.readBand (a.headerWidth j.n) (sourceRail y) (Serving.snap j o c j.s.compute) := by
  have early : enter j.s < j.s.process := by
    have := (interval j.s 0 b.room).2.2.1
    simp only [resetAge,Wave.origin,Fin.val_zero,zero_mul,add_zero] at this
    unfold enter;omega
  apply Ribbon.shifted (s:=j.s)
  refine wordHeld a j (b) obs (sourceFit y) le_rfl early.le (Nat.le_add_right _ _) ?_
  intro i site lane
  refine heldAt a j (b) site (Or.inl (railLow (sourceFit y) lane)) le_rfl early ?_
  intro d l u
  exact setsOfSilent (entrySilent _ _ l u (by
    have := smallRail y lane
    omega))

theorem byDeck (r y : Fin 3) :
    Ribbon.readBand (a.headerWidth j.n) (sourceRail y)
        (Serving.snap j o c (jobBegin j.s r y)) =
      Ribbon.readBand (a.headerWidth j.n) (sourceRail y) (Serving.snap j o c j.s.compute) := by
  have order := beforeReader j.s r y b.room
  have upper := (slotWindow a j (b) r y).stop
  have endAt := lt_of_le_of_lt (Nat.le_add_right _ _) upper
  have left : j.s.compute ≤ Warp.ready (localVisit j.s 0) := Nat.le_add_right _ _
  have slot : Serving.Deck j o lo hi pivot (enter j.s) :=
    ⟨b.strip,b.room,b.time,fun {_} on => ((b).small on).trans_le (Nat.le_add_right _ _),
      fun {_ _} on l h done => b.heated on l h ((Nat.le_add_right _ _).trans done)⟩
  have slice : Serving.Bounded j o lo hi c (enter j.s) (Warp.ready (localVisit j.s 0)) := by
    have later := dates j.s 0 b.room
    constructor
    intro i on u lo hi
    apply obs.cut i on
    · exact (Nat.le_add_right _ _).trans lo
    exact hi.trans (later.2.2.1.le.trans ((Nat.le_add_right _ _).trans later.2.2.2.le))
  refine Eq.trans ?_ ((afterLegalize a j slot slice y).trans (fromDeck a j b obs y))
  apply Ribbon.shifted (s:=j.s)
  refine wordHeld a j (b) obs (sourceFit y) left endAt.le order ?_
  intro i site lane
  refine heldAt a j (b) site (Or.inl (railLow (sourceFit y) lane)) left endAt ?_
  exact fun _ l _ => setsOfSilent (stableAfter a j site (smallRail y lane) l)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Legal
