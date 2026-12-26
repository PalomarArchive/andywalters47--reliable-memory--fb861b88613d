module

public import Ports.Stays
public import Survey23.Result
public import Gacs.Paper.Frontier.ReceiptCrossStamp
public import Gacs.Paper.Frontier.ReceiptWindowGoal

/-! CLAUDE_1, 24 December 2026. §§19.5, 20.2. The word a visible neighbour shows at an early date of a struck task is
the one of its latest supported capture. Nothing is asked here about where the strike falls. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Sender
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.QuietFlag FlagOwner
open WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {o : ℤ} {c t : Time}

/-- One supported capture is enough: the current word exists, is not older, and is what the neighbour shows. -/
theorem shown_word {e : j.Task} {k : Bool} (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true)
    (near : Ten.nearSide j.s.next.B e.x k o) (early : t ∈ Set.Ioo e.u e.v) (cap : Nineteen.supported j.r j.h o c t) :
    ∃ f, c ≤ f ∧ currentWord j.r j.h o f t ∧ j.paints (decoded j.r j.h o t)
        (Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) Uniform.Live.Slot.util
          (Ribbon.bands (Ribbon.receiver305 g).frame j.n (block j.s j.L j.h o f))) := by
  obtain ⟨n,rfl⟩ := grid_candidate j.r j.h o j.gridline cap.1.1
  have mem : n ∈ commits j.r j.h o t := (in_commits ..).mpr cap
  have someC : (commits j.r j.h o t).Nonempty := ⟨n,mem⟩
  let f : Time := ((commits j.r j.h o t).max' someC : ℕ)
  have after : (n:Time) ≤ f := Nat.cast_le.mpr (Finset.le_max' _ _ mem)
  have current : currentWord j.r j.h o f t := last_capture j.gridline someC
  obtain ⟨z,base,zt,alive,stamp⟩ := current.1.2.2.2 t ⟨current.1.2.1,le_rfl⟩
  obtain ⟨m,rfl⟩ := grid_candidate j.r j.h o j.gridline stamp
  have valid : m ∈ choices j.r j.h o ⌊t⌋₊ := (in_choices ..).mpr ⟨zt,alive,stamp⟩
  have available : (choices j.r j.h o ⌊t⌋₊).Nonempty := ⟨m,valid⟩
  have finalStamp := Nineteen.latest j.r j.h o j.gridline t available
  have atRead := MailTime.Floor.stampWord g j e init wide near early finalStamp
  have pick := current.earlier (base.trans (Nat.cast_le.mpr (Finset.le_max' _ _ valid))) finalStamp.1
  exact ⟨f,after,current,j.r.tracks.hue (block j.s j.L j.h o f),(atRead.trans (retained_at j.gridline pick)).trans
      (congrArg (Upper.stain (j.r.tracks.hue (block j.s j.L j.h o f)))
        (Ribbon.installedReads (p:=(Ribbon.receiver305 g).frame) (n:=j.n)
          (Ribbon.receiver305 g).scale ((Ribbon.receiver305 g).headerWidth j.n)
          (block j.s j.L j.h o f)).symm)⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Sender
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Sender.shown_word
