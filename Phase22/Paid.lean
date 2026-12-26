module

public import Phase22.Iteration

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Phase
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage

variable {g : Goal} {j : MachineStage g} {o x y X : ℤ} {a b t v u h r l z c : Time}
    {i m n k q D : ℕ} {e : j.New}

variable {w : Time} (route : Shoulder.Route j e c X z x b)
include route

theorem early (short : e.v ≤ b+1300*halfRead j.s)
    (site : i < j.s.Q) (inside : Stage.inside j.s i 1000000000000000)
    (safe : j.cleanStrip e.x i 1000000000000000 c e.v) :
    Early j e.x (pitch j e.x i) z b e.v := by
  intro t lo hi before mem
  let y := pitch j e.x i
  obtain ⟨r,date⟩ := route.resetDate
  have soon := Shoulder.beforeCompute j date (hi.trans short)
  have seen := route.meter date hi soon before inside safe site
    (le_self_add.trans (date.le.trans lo)) (by simp [arrives]) mem
  change r+(posAge j y t:Time)*j.s.low ≤ t at seen
  have age : (posAge j y t:Time)*j.s.high ≤ 2000*halfRead j.s := by
    have tight := mul_le_mul_of_nonneg_left (limits j.s).2.2.2.2
      (show (0:Time) ≤ posAge j y t from zero_le)
    have size := Blank.room j
    have pos := Damage.positive j.s
    rify at seen tight date hi short size pos ⊢
    linarith only [seen,tight,date,hi,short,size,pos]
  have low : phase j y t ≤ posAge j y t := min_le_left _ _
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr low) zero_le).trans
    (age.trans ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_self_add))

/-- Every member on this paid pitch has bounded circular age.
    The estimate does not require a read, write or uninterrupted membership. -/
theorem pointwise (ed : Edition (g:=g) j e.x i (a+2*j.s.high) w e.v)
    (stamp : a+584*halfRead j.s = b)
    (near : b ≤ z+2000000*j.s.high) (short : e.v ≤ b+1300*halfRead j.s)
    (site : i < j.s.Q) (inside : Stage.inside j.s i 1000000000000000)
    (safe : j.cleanStrip e.x i 1000000000000000 c e.v)
    (lo : b ≤ t) (hi : t ≤ e.v) (member : belonging j.A e.x (pitch j e.x i) t) :
    (phase j (pitch j e.x i) t:Time)*j.s.high ≤ 3000*halfRead j.s+50000*(t-b) :=
  pointwiseFrom e i route.init ed stamp near short
    (early route short site inside safe) lo hi member

theorem shallow (ed : Edition (g:=g) j e.x i (a+2*j.s.high) w e.v)
    (stamp : a+584*halfRead j.s = b)
    (near : b ≤ z+2000000*j.s.high) (short : e.v ≤ b+1300*halfRead j.s)
    (site : i < j.s.Q) (inside : Stage.inside j.s i 1000000000000000)
    (safe : j.cleanStrip e.x i 1000000000000000 c e.v)
    (lo : b ≤ t) (hi : t ≤ e.v) (member : belonging j.A e.x (pitch j e.x i) t) :
    let age := posAge j (pitch j e.x i) t
    min age (j.s.U-age) ≤ 100000000*j.s.Q :=
  restriction (j:=j) (y:=pitch j e.x i) (b:=b)
    (pointwise route ed stamp near short site inside safe lo hi member) (hi.trans short)

/-- The location, clocks, input, output and digit all come from the
    same premature switch. Only the terminal alternative can survive. -/
theorem transfer (near : b ≤ z+2000000*j.s.high) (short : e.v ≤ b+1300*halfRead j.s)
    (witness : Shoulder.Premature j e c z b) : Unequal j e c z b := by
  obtain ⟨a,w,f,k,q,v,date,jump,inside,safe,ed,late,lo,stop,act,read,lag,mem,high,changed,
    danger⟩ := witness
  refine ⟨a,w,f,k,q,v,date,jump,inside,safe,ed,late,lo,stop,act,read,lag,mem,high,changed,?_⟩
  have site := Scalar.inside (Ribbon.receiver305 g).scale f k
  have low := shallow route ed date near short site inside safe lo (read.before.le.trans stop.2) mem
  exact danger.resolve_left low.not_gt

end
end Gacs.Paper.Frontier.Cradle.Glass.Phase
