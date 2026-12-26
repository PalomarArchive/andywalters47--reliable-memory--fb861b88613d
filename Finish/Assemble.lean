module

public import Gacs.Paper.Frontier.DepositOutput
public import Wait.Wide

/-! CLAUDE_1, 23 December 2026. §§19.12, 20.2. The last step of `finishIsland` for a continuing colony: the
voted word in Hold at the last capture, right away from two pairs of whole symbols, is already the installed
value. Nothing is asked about the strike. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Stage Stage.Ballot Stage.Pending Shelter
open Live Live.Parity Live.Parity.Height
open scoped Classical
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 2200000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}

/-- **A wide held word at the last capture finishes the period.** -/
theorem of_wide (init : j.startBirth) (w : Slice) (h : Six.Schedule (completed e).window) {b : Bool}
    {date : Time} (clean : (output e w b).2.1.kind = .vac → output e w b = j.U.L.vacancy.vac)
    (tint : (output e w b).2.1.kind ≠ .vac → j.hueOf (output e w b) = rowHue j e.x date) (latest : Nineteen.last j.r j.h e.x date e.v)
    (held : Caller.WideHold (Ribbon.receiver305 g) j e.x date (output e w b)) :
    Twenty.finish j.r j.h e.x e.a e.v (projected g e w) := by
  let A := picked g
  let z := output e w b
  let p := packet A j
  let t := Ribbon.scalarInput j.s A.degree z
  have safe : protectedReads j.r j.h := fun _ _ =>
    Nineteen.transparent j.r j.h j.gridline j.ground.regular
      (j.guarded_handover (Assembly.receiver.room g) init)
  have cap := Twenty.captured_final j.gridline safe e.openAt e.event latest
  have label := Ribbon.roundTrip (p:=A.frame) (n:=j.n) A.scale (A.headerWidth j.n) z clean
  have shown : z = j.r.tracks.paint (j.r.tracks.hue (Nineteen.block j.s j.L j.h e.x date)) z := by
    refine Eq.trans ?_ (congrArg (fun c => Upper.stain c z) (hue_row A j).symm)
    by_cases gone : z.2.1.kind = .vac
    · exact (Upper.stain_vac gone).symm
    refine Eq.trans ?_ (Upper.stain_live gone).symm
    exact (show z = Upper.dye (j.hueOf z) z from rfl).trans (congrArg (fun c => Upper.dye c z) (tint gone))
  have data := shown.trans (congrArg (j.r.tracks.paint (j.r.tracks.hue (Nineteen.block j.s j.L j.h e.x date))) label.symm)
  obtain ⟨scar,near⟩ := Caller.wide_close A j cap held
  have delivered : Twenty.finish j.r j.h e.x e.a e.v z := by
    refine .inr ⟨⟨date,latest,t,fun _ => Ribbon.emptyPacket j.s A.degree,data,?_,?_⟩⟩
    · change Twenty.Voted p _ t _
      refine ⟨_,h.rounds,scar,(fun _ => p.code.encode t),fun _ _ _ _ => rfl,?_⟩
      intro i ok d
      have same : p.read (Nineteen.block j.s j.L j.h e.x date) i = p.code.encode t i := by
        by_contra ne
        obtain ⟨k,bad⟩ := near i ne
        exact ok k bad
      exact (congrFun same d).trans (Twenty.majority_correct _ 0 _ (fun _ _ => rfl)).symm
    intro i
    exact Finish.tally (p:=Ribbon.payPacket A.frame j.n A.scale i)
      h.rounds (fun _ => Ribbon.emptyPacket j.s A.degree) (fun _ => rfl) rfl
  have seen := (Cycle.departing j e safe delivered).1
  unfold Shelter.projected
  exact (congrArg (fun y : j.U.S => Twenty.finish j.r j.h e.x e.a e.v
    (j.U.L.rand y,j.U.Tr (arg g e w))) seen).mpr delivered

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit

#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.of_wide
