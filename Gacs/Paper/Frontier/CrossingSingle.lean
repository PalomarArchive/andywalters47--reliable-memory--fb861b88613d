module

public import Gacs.Paper.Frontier.CrossingTrace

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Crossing
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3600
set_option maxHeartbeats 1200000

variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ} {o : ℤ} {lo hi u t w : Time}
    {i k pivot : ℕ} {r : Fin 3}


open Live.TailRails

/-- Only the local suffix matters once the marked and pre-tally votes
are read. A paid operation on the last two clocks can be repeated.
All tag conditions are on the same pitch. -/
theorem onePitch (bit : Bool)
    (life : MemberRun j.A (point j o i) u t)
    (limit : ∀ v ∈ Set.Icc u t, heightAt j o i v < j.s.U-1)
    (forward : ∀ v w, u ≤ v → v ≤ w → w ≤ t → heightAt j o i v ≤ heightAt j o i w)
    (atSnap : first j.s ≤ heightAt j o i u ∧ heightAt j o i u ≤ tallyAt j.s)
    (late : commitAt j.s < heightAt j o i t)
    (ok : ∀ v ∈ Set.Ico u t, first j.s ≤ heightAt j o i v →
      tag false (memory a j o i v).votes.order) :
    (memory a j o i t).narrow (Slot.box Slot.hold bit) =
      expected false (memory a j o i u) bit := by
  let F := combined (memory a j o i u).narrow bit
  have endState : track j.s bit F (heightAt j o i t) (memory a j o i t).narrow := by
    apply localTrace (fun k x => track j.s bit F k x.narrow) life limit
      (original bit _ atSnap.1 atSnap.2)
    intro v w old new tick action up before
    have start := before.1
    exact pushed before (forward _ _ old.1 tick.le new.2) up
      (activeMove (a:=a) (j:=j) action (life.live v ⟨old.1,old.2.le⟩) (life.live w new)
        (limit _ ⟨old.1,old.2.le⟩) bit start (ok v old start))
  exact (endState.2.2.2.2 late).trans (distribute _ bit)

/-- Unmasked output coordinate through the actual Finish. No hypothesis
covers a second site and the retained carrier can end at any low age. -/
theorem saved {cap : Time} (bit : Bool)
    (life : MemberRun j.A (point j o i) u t)
    (limit : ∀ v ∈ Set.Icc u t, heightAt j o i v < j.s.U-1)
    (forward : ∀ v w, u ≤ v → v ≤ w → w ≤ t → heightAt j o i v ≤ heightAt j o i w)
    (atSnap : first j.s ≤ heightAt j o i u ∧ heightAt j o i u ≤ tallyAt j.s)
    (late : j.s.growing ≤ heightAt j o i t)
    (ok : ∀ v ∈ Set.Ico u t, first j.s ≤ heightAt j o i v →
      tag false (memory a j o i v).votes.order)
    (stay : Caller.Protected a j (point j o i) t cap)
    (young : heightAt j o i cap < j.s.compute) :
    (memory a j o i cap).narrow (Slot.box Slot.util bit) =
      expected false (memory a j o i u) bit := by
  have paid := funded a j
  unfold doneAt at paid
  exact carryBit late (onePitch bit life limit forward atSnap (by omega) ok) stay young

/-- While the leave order is read in Process, Hold stays as it is. -/
theorem keptPitch (bit : Bool)
    (life : MemberRun j.A (point j o i) u t)
    (limit : ∀ v ∈ Set.Icc u t, heightAt j o i v < j.s.U-1)
    (gone : ∀ v ∈ Set.Ico u t, j.s.process ≤ heightAt j o i v ∧
      tag true (memory a j o i v).votes.order) :
    (memory a j o i t).narrow (Slot.box Slot.hold bit) =
      (memory a j o i u).narrow (Slot.box Slot.hold bit) := by
  apply localTrace (fun _ x => x.narrow (Slot.box Slot.hold bit) =
    (memory a j o i u).narrow (Slot.box Slot.hold bit)) life limit rfl
  intro v w old new _ action _ prior
  have member : (j.cell (j.h (point j o i) v)).2.kind = .member :=
    life.live v ⟨old.1,old.2.le⟩
  let z := headAt j.r j.h ⟨point j o i,v⟩
  have h : z.kind = .member := member
  have law : Twelve.legal z.toHead := j.legal_read _ _
  have pos : innerAddr j.s z.addr := by simpa only [Twelve.legal,h] using law
  have on : z.addr.val.toNat < j.s.Q := by unfold innerAddr at pos; omega
  exact (wipeMove (a:=a) (j:=j) action member (life.live w new)
    (limit _ ⟨old.1,old.2.le⟩) bit (gone v old).1 on (gone v old).2).trans prior

end
end Gacs.Paper.Frontier.WorkBand.Crossing
