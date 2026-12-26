module

public import Gacs.Paper.Frontier.ReceiptCoilReceive

/-! §18.1. Follow the selected copy. A held mobile stamp cannot move until the same copy is seen ahead at its proof rank. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Live.Mail Live.Mail.Drain
namespace Coil
open ClearLine Spool.Mark
set_option maxRecDepth 3200
set_option maxHeartbeats 600000
variable {s : Level} {S D : Type} {A : Scene s S D} {lo hi u v t w z : Time}
  {axis : ℤ → ℤ} {takeAt : ℤ → S → Option Token} {p b m : Token}
  {d q i y : ℤ} {book : Time → Sheet}
local notation "L" => lane A axis takeAt
local notation "H" => A.M.P.upper
local notation "base" => fee book w p
local notation "result" => hit A axis takeAt q book p w

variable (a : Pulse A axis takeAt lo hi d q book w p)
  (clear : ∀ m, p.home < m → m < q → lane A axis takeAt w m ≠ some p)
include a clear

omit clear in
theorem Pulse.startAt : d ≤ p.home ∧ p.home < q ∧ 0 ≤ d ∧ d+2 ≤ q := by
  have c := (a.log.data w ⟨a.since,a.left⟩).chart
  exact ⟨c.lower a.tag,(c.bounded a.tag).stop,c.start,c.size⟩

omit clear in
theorem Pulse.home (late : w ≤ t) : result t p.home :=
  ⟨w,⟨le_rfl,late⟩,a.issued,a.tag,fun _ => rfl⟩

omit a clear in
theorem hit.extend (arr : result u i) (last : u ≤ t) : result t i := by
  obtain ⟨z,zs,done⟩ := arr
  exact ⟨z,⟨zs.1,zs.2.trans last⟩,done⟩

omit clear in
theorem Pulse.detected (fresh : L w i ≠ some p) (late : w ≤ t) (last : t ≤ hi)
    (tag : L t i = some p) (rank : i+1 < 2*q → (book t).rate i = base) :
    result t i := by
  have m := (a.log.data t ⟨a.since.trans late,last⟩).chart
  have endAt := (m.bounded tag).coming
  have large := a.startAt
  have floor := (m.lower tag).trans (m.bounded tag).passed
  have run := a.run i floor (by omega)
  obtain ⟨u,prior,sw,old,top⟩ := Thirteen.latest run.ground.regular.right
    run.ground.regular.finite (axis i) t
  have still (z : Time) (first : u ≤ z) (endAt : z ≤ t) : L z i = L u i := by
    apply congrArg (takeAt i)
    by_contra bad
    obtain ⟨v,start,finish,change⟩ := Thirteen.change_between run.ground.regular.right first bad
    exact start.not_ge (top v (finish.trans endAt) change)
  have original := (still t prior le_rfl).symm.trans tag
  have start : w ≤ u := by
    by_contra! e
    exact fresh ((still w e.le late).trans original)
  refine ⟨u,⟨start,prior⟩,sw,original,fun far => ?_⟩
  have seen := (a.log.moves u t (a.since.trans start) prior last).still
    (a.log.data u ⟨a.since.trans start,prior.trans last⟩) ⟨floor,far⟩ still prior
  exact seen.2.symm.trans (rank far)

omit clear in
theorem Pulse.held (fresh : p.home < i+1 → L w (i+1) ≠ some p) (found : result t i) (before : i < q+p.home)
    (miss : ¬ result t (i+1)) (last : t ≤ hi) :
    L t i = some p ∧ (book t).rate i = base := by
  obtain ⟨v,⟨start,endAt⟩,sw,tag,mark⟩ := found
  have first := a.since.trans start
  have snap := (a.log.data v ⟨first,endAt.trans last⟩).chart
  have info := snap.bounded tag
  have near := info.passed
  have floor := snap.lower tag
  have top := info.stop
  have on : inside d q i := ⟨by omega,by omega⟩
  have run := a.run _ on.1 (by omega)
  have still (z : Time) (late : v ≤ z) (endZ : z ≤ t) : L z i = L v i := by
    by_contra changed
    obtain ⟨r,after,stop,turned,diff,steady⟩ := firstExit
      (x:=axis i) (P:=fun x => takeAt i x = L v i)
      run.ground.regular.right run.ground.regular.finite late rfl changed
    have cutoff := stop.trans (endZ.trans last)
    obtain ⟨u,call⟩ := run.read_switch (first.trans_lt after) cutoff turned
    have paid : v ≤ u := le_of_not_gt (fun e => call.stable v e after sw)
    have early := call.before.le.trans cutoff
    have own : L u i = some p := (steady u paid call.before).trans tag
    have held : (book u).rate i = base :=
      ((a.log.moves v u first paid early).still (a.log.data _ ⟨first,endAt.trans last⟩)
        on (fun x l h => steady x l (h.trans_lt call.before)) paid).2.trans (mark on.2)
    have no : L u (i+1) ≠ some p := by
      intro fore
      apply miss
      exact (a.detected (fresh (by omega)) (start.trans paid) early fore
        (fun far => (a.toRelay.equal on (first.trans paid) early own fore (by omega)).trans held)).extend
          (call.before.le.trans (stop.trans endZ))
    have choice := a.step _ on.1 (by omega) _ _ (first.trans paid) cutoff call
    apply diff
    change L r i = L v i
    rw [tag]
    rcases choice.choice with coasted|⟨h,_⟩|rest
    · rw [coasted]; simp [coast,own,no,before.ne]
    · rw [own] at h; contradiction
    exact rest.stays.trans own
  exact ⟨(still t endAt le_rfl).trans tag,((a.log.moves v t first endAt last).still
    (a.log.data _ ⟨first,endAt.trans last⟩) on still endAt).2.trans (mark on.2)⟩


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime



