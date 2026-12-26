module

public import Wake22.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Wake
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Shoulder (digit)

open Phase (phase Budget Early)

theorem computeScale (s : Level) : scale s ≤ s.compute :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ s.plan.positive))

theorem hot {s : Level} {m : ℕ} (room : 400000000 ≤ s.plan.R)
    (lo : s.compute ≤ m) (hi : m < limit s) : scale s ≤ 4*min m (s.U-m) := by
  have price := Nat.mul_le_mul_right s.Q (Nat.mul_le_mul_right s.next.P room)
  have cost := computeScale s
  have reserve : 4*(300000000*s.next.P*s.Q) ≤ 3*scale s := by
    unfold scale
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    have h := Nat.mul_le_mul_left 3 price
    rw [← Nat.mul_assoc,← Nat.mul_assoc] at h
    exact h
  unfold Level.U Level.stop Level.growing
  unfold limit at hi
  unfold scale at *
  omega

/-- Only members at this fixed pitch up to the requested date q are
    used. The later observation e.v supplies coverage without a time cap. -/
theorem phaseBy (route : Shoulder.Route j e c X z x b)
    (ed : Edition (g:=g) j e.x i (a+2*j.s.high) w e.v)
    (stamp : a+584*halfRead j.s = b) (near : b ≤ z+2000000*j.s.high)
    (site : i < j.s.Q) (inside : Stage.inside j.s i 1000000000000000)
    (safe : j.cleanStrip e.x i 1000000000000000 c e.v)
    (lo : b ≤ q) (hi : q ≤ e.v) (mem : belonging j.A e.x (pitch j e.x i) q)
    (time : ∀ r, r+200000*j.s.high=b → q < r+(j.s.compute:Time)*j.s.low) :
    Budget j (pitch j e.x i) b q := by
  refine Phase.pointwiseUntil e i route.init ed stamp near hi ?_ lo le_rfl mem
  intro t begin₀ stop before member
  let y := pitch j e.x i
  obtain ⟨r,date⟩ := route.resetDate
  have soon := stop.trans_lt (time r date)
  have seen := route.meter date (stop.trans hi) soon before inside safe site
    (le_self_add.trans (date.le.trans begin₀)) (by simp [arrives]) member
  change r+(posAge j y t:Time)*j.s.low ≤ t at seen
  have low : Phase.phase j y t ≤ posAge j y t := min_le_left _ _
  unfold Budget
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr low) zero_le) ?_
  have tight := mul_le_mul_of_nonneg_left (limits j.s).2.2.2.2
    (show (0:Time) ≤ posAge j y t from zero_le)
  have size := Blank.room j
  have pos := Damage.positive j.s
  have shift := tsub_add_cancel_of_le begin₀
  rify at seen tight date size pos begin₀ shift ⊢
  linarith only [seen,tight,date,size,pos,begin₀,shift]

theorem phaseIfEarly (route : Shoulder.Route j e c X z x b)
    (ed : Edition (g:=g) j e.x i (a+2*j.s.high) w e.v)
    (stamp : a+584*halfRead j.s = b) (near : b ≤ z+2000000*j.s.high)
    (site : i < j.s.Q) (inside : Stage.inside j.s i 1000000000000000)
    (safe : j.cleanStrip e.x i 1000000000000000 c e.v)
    (lo : b ≤ q) (hi : q ≤ e.v) (mem : belonging j.A e.x (pitch j e.x i) q)
    (early : 12000*halfRead j.s + 200000*(q-b) < (scale j.s : Time)*j.s.high) :
    Budget j (pitch j e.x i) b q := by
  apply phaseBy route ed stamp near site inside safe lo hi mem
  intro r date
  have size := Blank.room j
  have pos := Damage.positive j.s
  have cap := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (computeScale j.s))
    (show 0 ≤ j.s.high from zero_le)
  have tight := mul_le_mul_of_nonneg_left (limits j.s).2.2.2.2
    (show (0:Time) ≤ j.s.compute from zero_le)
  have shift := tsub_add_cancel_of_le lo
  rify at size pos cap tight date early shift lo ⊢
  linarith only [size,pos,cap,tight,date,early,shift,lo]

theorem price (route : Shoulder.Route j e c X z x b)
    (ed : Edition (g:=g) j e.x i (a+2*j.s.high) w e.v)
    (stamp : a+584*halfRead j.s = b) (near : b ≤ z+2000000*j.s.high)
    (site : i < j.s.Q) (inside : Stage.inside j.s i 1000000000000000)
    (safe : j.cleanStrip e.x i 1000000000000000 c e.v)
    (lo : b ≤ q) (hi : q ≤ e.v) (mem : belonging j.A e.x (pitch j e.x i) q)
    (start : j.s.compute ≤ posAge j (pitch j e.x i) q)
    (stop : posAge j (pitch j e.x i) q < limit j.s) :
    (scale j.s : Time)*j.s.high ≤ 12000*halfRead j.s + 200000*(q-b) := by
  by_contra! early
  have bound := phaseIfEarly route ed stamp near site inside safe lo hi mem early
  have deep : scale j.s ≤ 4*Phase.phase j (pitch j e.x i) q :=
    hot (Stage.Pending.room_of_width j.s (Assembly.receiver.room g)) start stop
  have paid := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr deep) (show 0 ≤ j.s.high from zero_le)
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at paid
  unfold Budget at bound
  rify at early paid bound
  linarith only [early,paid,bound]

end
end Gacs.Paper.Frontier.Cradle.Glass.Wake
