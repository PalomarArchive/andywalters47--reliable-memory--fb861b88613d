module

public import Gacs.Paper.Frontier.CrossingInduct
public import Gacs.Paper.Uniform.LiveBill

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


open Gap15

def installAt (s : Level) := Protection.endAt ⟨s,0,305⟩ - s.Q
def commitAt (s : Level) := Protection.endAt ⟨s,0,305⟩
def doneAt (s : Level) := commitAt s + s.Q

theorem relative (s : Level) :
    s.process ≤ first s ∧ first s + 118*s.Q = tallyAt s ∧
    tallyAt s + s.Q = installAt s ∧ installAt s + s.Q = commitAt s := by
  unfold first tallyAt installAt commitAt Protection.endAt Protection.begin Protection.cut Visit.gap
  dsimp only
  omega

theorem funded (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    (j : Stage a.design δ) : doneAt j.s < j.s.growing := by
  let v : Visit := ⟨j.s,0,305⟩
  let arg : Wave.Triple (a.frame.lev j.n) :=
    ⟨Upper.vacancy _ _,fun _ => Upper.vacancy _ _,fun _ => false⟩
  have time := v.inTime (a.funded j.n arg).ready
  have size := (stages j.s).1
  change Protection.endAt v + j.s.Q < _
  unfold Visit.total at time
  unfold Protection.endAt Protection.begin Protection.cut
  change j.s.process + v.refreshCost + (3*v.passCost + v.gap) + j.s.Q < _
  have half : v.s.Q = j.s.Q := rfl
  have speed : v.s.growing = j.s.growing := rfl
  have costs : v.s.process = j.s.process := rfl
  omega

variable (b : Stretch j o lo hi pivot)
include b

theorem finishAge (on : i < j.s.Q) : j.s.growing ≤ heightAt j o i hi := by
  have ab : lo ≤ hi := le_self_add.trans b.time
  have inside := Nat.lt_of_succ_lt b.strip.inside.2
  have dist := pitch_distance (s:=j.s) (n:=j.s.Q) (b.strip.rows hi ⟨ab,le_rfl⟩).2.1
    on pivot inside (by omega) (by omega)
  have high : ¬j.belowAt o pivot hi := b.late
  unfold Stage.belowAt Level.U Level.stop at high
  change _ ≤ (stateRow j.r j.h o hi i).age.val
  omega

/-- One actual input date of pitch zero, with room for every other
clock's skew in both directions. No per-bit choice of observation. -/
theorem snapshot : ∃ d ∈ Set.Icc lo hi, available a j o d := by
  let k := first j.s + 2*j.s.Q
  have size := stages j.s
  have on : 0 < j.s.Q := by omega
  have first₀ := b.small on
  have last₀ := finishAge b on
  have cheap := compute j.s b.room
  have spread := relative j.s
  have fee := funded a j
  unfold doneAt at fee
  have left : heightAt j o 0 lo < k := by unfold k; omega
  have far : k < heightAt j o 0 hi := by unfold k; omega
  obtain ⟨d,v,ld,vh,tick,age,_⟩ := sourceAt (b.run on)
    (Ballot.notCut b.strip on b.time) k 0 (fun _ => ()) (fun _ => ()) (by
      intro grid n lt change
      obtain ⟨w,act,prior⟩ := PairGrid.active (A:=j.A) grid (b.run on) lt change
      exact ⟨w,act,prior,fun _ => (ite_self _).symm⟩) left far
  have date : d ∈ Set.Icc lo hi := ⟨ld.le,tick.before.le.trans vh⟩
  refine ⟨d,date,?_⟩
  intro i onI
  have row := (b.strip.rows d date).2.1
  have near := pitch_distance (s:=j.s) (n:=j.s.Q) row on i onI (by omega) (by omega)
  have back := pitch_distance (s:=j.s) (n:=j.s.Q) row onI 0 on (by omega) (by omega)
  change (stateRow j.r j.h o d 0).age.val = first j.s + 2*j.s.Q at age
  change first j.s ≤ (stateRow j.r j.h o d i).age.val ∧
    (stateRow j.r j.h o d i).age.val ≤ tallyAt j.s
  omega

/- Only the one local protected carrier is used from high to low. -/
omit b in
theorem carryBit {d cap : Time} {bit value : Bool}
    (late : j.s.growing ≤ heightAt j o i d)
    (atD : (memory a j o i d).narrow (Slot.box Slot.hold bit) = value)
    (stay : Caller.Protected a j (point j o i) d cap)
    (young : heightAt j o i cap < j.s.compute) :
    (memory a j o i cap).narrow (Slot.box Slot.util bit) = value :=
  (Caller.deliverHold a j stay late young bit).trans atD

theorem transfer {d cap : Time} {wipe : Bool} (done : output a j o hi d wipe)
    (cs : Caller.Clip j o lo hi cap pivot) (land : Nineteen.captures j.r j.h o cap) :
    carried a j o cap d wipe := by
  intro i on bit
  refine carryBit (finishAge b on) (done i on bit) (Caller.protectedClip a j cs on) ?_
  have row := land.2.1.now
  have size := (stages j.s).1
  have low := row.2
  have cheap := compute j.s b.room
  have h := pitch_distance (s:=j.s) (n:=j.s.Q) row.1.2.1
    (by omega : j.s.Q/2 < j.s.Q) i on (by omega) (by omega)
  change (stateRow j.r j.h o cap i).age.val < j.s.compute
  change 4*(stateRow j.r j.h o cap (j.s.Q / 2)).age.val ≤ 3*j.s.Q at low
  omega

end
end Gacs.Paper.Frontier.WorkBand.Crossing
