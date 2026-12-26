module

public import Gacs.Paper.Frontier.ReceiptTransitForward

/-! §18.1. Discharge initial stamp validity and distinctness from a seed of physical silence along both files. The launch can happen locally, with unrelated scratch space and other lanes left unconstrained. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ) {x y : ℤ} {w u v t lo hi : Time} {k l : Bool} {f : Live.Field}

open Live.Mail Live.Mail.Drain
namespace ClearLine
variable {fromRow intoRow : ℕ → ℤ} {i : ℤ} {n : ℕ}

local notation "Cells" => physical j.s fromRow intoRow
local notation "J" => journal a j fromRow intoRow k f
local notation "X" => sight a j

variable {seed : Time}
    (q : Quiet a j fromRow k f lo seed hi)
    (r : ReadyRow a j intoRow k f lo seed hi)
include q r

theorem priorClear (time : u ∈ Set.Icc lo seed) (on : within j.s i) :
    box a j (j.h (Cells i) u) k (land j.s i) f = none := by
  obtain ⟨m,l,ok,rfl⟩ := splitPos a j on
  rw [atPitch a j ok l,half a j ok l]
  cases l
  · exact q.clear _ ok _ time
  exact r.quiet _ ok _ time

theorem beforeStart (time : u ∈ Set.Icc lo seed) (i : ℤ) :
    J u i = none := by
  by_cases inSlot : within j.s i
  · have good := priorClear a j q r time inSlot
    unfold journal lane probe
    rw [ite_eq_left inSlot]
    change (box a j (j.h (Cells i) u) k (land j.s i) f).map _ = _
    rw [good];rfl
  exact off a j inSlot

theorem fromSilence : seedSafe a j fromRow intoRow k f lo hi := by
  have clean (t : Time) (d : t ∈ Set.Icc lo seed) :
      intact a j fromRow intoRow k f t := by
    intro i on tag seen
    rw [priorClear a j q r d on] at seen
    contradiction
  exact ⟨clean _ ⟨le_rfl,le_self_add.trans q.window⟩,.inr
    (fun t d e => clean t ⟨d.1,e.le.trans q.window⟩)⟩

omit r in
theorem markedAs (opening : Opened a j fromRow k f lo seed hi n w)
    (on : u ∈ Set.Ico lo w) (call : PhysicalRead j.A (fromRow n) u w)
    (written : sentAt a j fromRow k f n w =
      some (Live.issued (X (fromRow n) u).center.here f)) :
    let face := (X (fromRow n) u).center.here
    let p : Token := ⟨n,face.age,(Live.issued face f).flag⟩
    J w n = some p ∧ Drain.packet j.s k true p = stamped .touching (Live.issued face f) := by
  have shape := (postSite (f:=f) a j q.line opening.active on.1 opening.paid call).2.1
  let face := (X (fromRow n) u).center.here
  let p : Token := ⟨n,face.age,(Live.issued face f).flag⟩
  have ok : Live.Mail.within j.s p.home := ⟨by simp [p],by simpa [p] using opening.active⟩
  have direct : Live.issued face f = Drain.packet j.s k false p := by
    unfold Drain.packet Live.Mail.mark p Live.issued
    dsimp only
    rw [show face.addr = _ from shape]
  refine ⟨?_,?_⟩
  · change J w (Drain.offset j.s false n) = some p
    rw [raw a j opening.active]
    change (sentAt a j fromRow k f n w).map (decode j.s k) = some p
    rw [written,direct,Option.map_some,decode_packet ok]
  change Drain.packet j.s k true p = stamped _ (Live.issued face f)
  rw [direct];rfl
end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

