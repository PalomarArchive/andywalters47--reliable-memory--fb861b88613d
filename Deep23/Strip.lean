module

public import Deep23.Stock
public import Deep23.Young
public import Soundings23.BindPeak

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}

set_option maxHeartbeats 3200000
set_option maxRecDepth 4400
namespace Deep
open WorkBand.Cycle.Shelter.Duet Ridge Splice
variable {r : Soundings.Row j e} {a : Time}

/-- Start the strip well after the damage. Its terminal cohort comes
from a paid slot, at a date that need not equal the arm reading. -/
theorem terminal (init : j.startBirth) (long : r.z+400000000000000000000*halfRead j.s ≤ r.T) :
    ∃ t, r.z+100000000000000000000*halfRead j.s ≤ t ∧ t ≤ r.T ∧
      Thrust.Strip j r.o (r.z+18*j.s.high) (r.z+1300*halfRead j.s) t := by
  have H := Span.wide j
  have hi := Damage.positive j.s
  have pos := Thrust.positive j
  obtain ⟨X,b,owner⟩ := FirstInk.latest (g:=g) (j:=j) r.mem
  have old := r.owners X b owner
  let q := r.z+100000000000000000000*halfRead j.s
  let w := r.z+1300*halfRead j.s
  let d := r.z+18*j.s.high
  have bw : b+1202*halfRead j.s ≤ w := by
    unfold w;rify at H hi old ⊢;linarith only [H,hi,old]
  have dw : d+10*j.s.high+1202*halfRead j.s ≤ w := by
    unfold d w;rify at H hi ⊢;linarith only [H,hi]
  have wq : w ≤ q := by
    unfold w q;rify at pos ⊢;linarith only [pos]
  have short : q+11000000000*halfRead j.s ≤ r.T := by
    unfold q;rify at long pos ⊢;linarith only [long,pos]
  obtain ⟨t,⟨qt,late⟩,cand,_⟩ := Home.slot (r:=q) init r.dry r.mem owner (dw.trans wq) (bw.trans wq) short
  have tt : t ≤ r.T := by
    rify at H hi short late ⊢;linarith only [H,hi,short,late]
  have own : LastOwner (g:=g) j r.o X b t :=
    ⟨owner.1,(le_self_add.trans bw).trans (wq.trans qt),fun y p pt => owner.2.2 y p (pt.trans tt)⟩
  have area : j.clearBand r.o d t := fun x h u l b => r.dry x h u l (b.trans (add_le_add_left tt _))
  refine ⟨t,qt,tt,init,area,le_self_add.trans dw,?_,cand.2.2⟩
  intro v interval y base role
  exact Blackout.noLate cand.2.2 own area (by omega) (bw.trans interval.1)
    (dw.trans interval.1) interval.2 interval.2 base role

theorem youngLaunch (seed : Basin.Seeded r)
    (lo : r.z+10000000000000*halfRead j.s ≤ a)
    (hi : a ≤ r.z+40000000000000000000*halfRead j.s) (before : a ≤ r.T)
    (entry : Thrust.launchRow j r.o a) (heat : Thrust.hot j r.o a) :
    ∀ k < j.s.Q, (stateRow j.r j.h r.o a k).age.val ≤ 20000000000000000000000000000*j.s.Q := by
  have H := Tide.large_half j
  have pos := Damage.positive j.s
  have start : r.z+10000*j.s.high ≤ a := by
    rify at H pos lo ⊢;linarith only [H,pos,lo]
  have short : a ≤ r.z+1000000000000000000000000000*halfRead j.s :=
    hi.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  intro k site
  have here := Sprout.stamped (entry a ⟨le_rfl,le_self_add⟩) site
  have split := splitThrough seed start (before.trans r.window) short here
  rcases split with young|top
  · exact young
  have bound := heat k site
  change 10000000000*j.s.Q ≤ min (j.data (pitch j r.o k) a).core.val.age.val
    (j.s.U-(j.data (pitch j r.o k) a).core.val.age.val) at bound
  have size := stockWidth j
  omega

theorem lastAge (seed : Basin.Seeded r)
    (lo : r.z+10000000000000*halfRead j.s ≤ a)
    (hi : a ≤ r.z+40000000000000000000*halfRead j.s) (before : a ≤ r.T)
    (entry : Thrust.launchRow j r.o a) (heat : Thrust.hot j r.o a) : Long r := by
  have young := youngLaunch seed lo hi before entry heat
  have H := Tide.large_half j
  have pos := Damage.positive j.s
  have start : r.z+18*j.s.high+10*j.s.high ≤ a := by
    rify at H pos lo ⊢;linarith only [H,pos,lo]
  let n := 1000000000000000000000000000000000000*j.s.Q
  have age (k : ℕ) (site : k < j.s.Q) :
      (stateRow j.r j.h r.o a k).age.val+2*n+3 < j.s.process := by
    have cap := young k site
    have price := processRoom j
    have Q := stockWidth j
    unfold n
    omega
  have paid := Crown.noRunIn r start before entry heat age
  refine ⟨seed,a,lo,hi,before,entry,heat,young,?_⟩
  simpa only [n,Nat.cast_mul,Nat.cast_ofNat,halfRead,mul_assoc] using paid

end Deep
end
end Gacs.Paper.Frontier.Cradle.Glass
