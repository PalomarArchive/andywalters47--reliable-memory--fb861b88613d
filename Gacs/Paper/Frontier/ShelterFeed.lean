module

public import Gacs.Paper.Frontier.ShelterPanel

/-! §19. The physical reader and two voted adjacency bits really
initialize the recovered computation given agreement at the
single selected home word. This does not assume a common date. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading Loading.Adj
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}



open Caller.Field Live.Parity.Height Live.Recover



/-- A pass runs in the color of the capture. -/
theorem pass_hue (init : j.startBirth) {s : Six.Schedule (completed e).window} {r : Fin 3} (p : Record e r)
    (ok : fitsSix e s r p) : rowHue j e.x p.a = rowHue j e.x e.u := by
  have cap := Post.firstCut (Ribbon.receiver305 g) j e (Assembly.receiver.room g) init
  have top : p.a ≤ s.summit := by
    rw [ok.2.1]
    exact (s.compute r).order.le.trans (s.compute r).right.hi.le
  exact hue_kept (ink_on (Ribbon.receiver305 g) j) (Nat.lt_of_succ_lt s.above.core.inner.2) cap.1.2.2.1
    (p.run.passage.strip.rows p.a ⟨le_rfl,p.within.2.1.le⟩).1 s.above.life ⟨p.within.1,top⟩

theorem feed : FeedGoal := by
  intro g j e restore init other p w r home
  let A := Ribbon.receiver305 g
  have button := readInputs g e restore init other
  have paid : Feeds j e.x p.a p.b r (arg g e w) := by
    have bound : (links j).base + 3*(links j).word < j.s.Q :=
      (cost (sized A) j.n (arg g e w)).1
    have lew : (links j).word ≤ (links j).base+3*(links j).word := by omega
    have paint := p.run.passage.painted (ink_on A j)
    rw [pass_hue init p (scheduled e restore init other)] at paint
    apply inletAt A j p.run.passage p.beforeInit (dressed A j p.run.passage p.beforeInit (lew.trans bound.le)
      (p.supply (bareArg g e w) home button.2.1) paint fun d => button.2.2 _ (ink_on A j) d)
    intro d i hit
    exact button.2.2 i (lt_of_lt_of_le hit (lew.trans bound.le)) d
  exact ⟨paid,fromPins g e restore init (picked e restore init other) paid⟩

#print axioms feed
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
