module

public import Estuary23.Prior

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Harbor
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template Live.Parity Live.Parity.Height Live.Recover
open Stage Gap15 Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Loading
open Caller.Field
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {o : ℤ} {T c D : Time} {k : j.Task}

variable {r : Fin 3}
local notation "A" => Ribbon.receiver305 g
local notation "start" => seedAt j.s k.u

/-- Read the notice at the actual job chosen by Shelter. To compare it
with the old slot, use its own physical Compute crossing on that row.
There is no uniqueness assumption on the choice of times. -/
theorem exactSide (p : Record k r) (b : Range j k.x k.u T D)
    (fund : 3*j.s.high ≤ k.u) (last : p.b ≤ D) (d : Bool) :
    p.seen d = (bareMachine A j k.x start D).side d := by
  let a := Ribbon.receiver305 g
  let y := Record.column d
  let ℓ := jobBegin j.s r y
  let m := Caller.Field.moment a j k.x start D
  let c : ℕ → ℕ → Time := fun i n => if n = ℓ then p.dates i n else m i n
  have left : start ≤ p.a :=
    le_self_add.trans ((seed_date fund).le.trans p.within.1)
  have bound : j.s.compute < ℓ := by
    have before : j.s.compute ≤ Wave.origin j.s r := Nat.le_add_right _ _
    have q := (stages j.s).1
    unfold ℓ jobBegin
    dsimp only
    omega
  have dates : Serving.Dates j k.x start D c := by
    constructor
    intro i on n early late
    by_cases eq : n=ℓ
    · subst n
      have paid := p.onTime (y:=y) on le_rfl (jobSpan a j r y).2.1
      obtain ⟨q,h,v,age⟩ := paid.rose
      simp only [c,ite_true]
      exact ⟨⟨left.trans paid.date.1,paid.date.2.trans last⟩,paid.atAge,q,left.trans_lt h,v,age⟩
    simp only [c, ite_eq_right eq]
    exact (b.dates fund).cut i on n early late
  have old := Legal.byDeck a j (b.deck fund) dates r y
  have rail : sourceRail y = Slot.retrieved d := by cases d <;> rfl
  rw [rail] at old
  have written : Serving.snap j k.x c ℓ = Serving.snap j k.x p.dates ℓ := by
    funext i l
    simp only [Serving.snap,c,ite_true]
  refine Eq.trans (congrArg (Ribbon.readBand (a.headerWidth j.n) (Slot.retrieved d)) written.symm) (old.trans ?_)
  change Ribbon.readBand (a.headerWidth j.n) (Slot.retrieved d) _ =
    Ribbon.readBand (a.headerWidth j.n) (Slot.retrieved d) (rawAt a j k.x start D)
  apply Ribbon.shifted
  apply Post.packed (s:=j.s) (t:=Slot.retrieved d) (u:=Slot.retrieved d) a.scale
  intro i lane bit
  have on := Post.fits a.scale bit
  have own : Live.Parity.Pulse.own (Slot.box (Slot.retrieved d) lane) := by
    cases d
    · exact railOwned 0 lane
    exact railOwned 2 lane
  unfold Serving.snap rawAt
  simp only [Serving.plane,c,m,ite_eq_left own]
  split_ifs with h₁ h₂ h₃ <;> first | rfl | exact (bound.ne h₁).elim | exact (h₃ on).elim

end
end Gacs.Paper.Frontier.Cradle.Glass.Harbor
