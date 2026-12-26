module

public import Soundings23.Pin
public import Soundings23.ReadAcross23
public import Soundings23.BindPeak
public import Estuary23.Result

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage
open Stage.Doom
open Spine Spine.Passage.Chain
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {a b t v u w h r p q z c l d s E T : Time}
    {i k n m : ℕ} {e : j.New} {D : Bool}


open Stage.SingleFlag

theorem readRoom (j : MachineStage g) :
    8*j.s.Q+10000000000000000000000000000*j.s.Q < j.s.process ∧
    j.s.process+8*j.s.Q+10000000000000000000000000000*j.s.Q < j.s.U := by
  have R : 1000000000000000000000000000000 ≤ j.s.plan.R :=
    (show 1000000000000000000000000000000 ≤ Lift21.wideEnough by decide).trans (Assembly.receiver.room g)
  have p : 0 < j.s.next.P := by
    change 0 < P j.s.plan.R (j.s.n+1)
    rw [(Eleven.pack_eq j.s.plan _).1]
    exact pow_pos (lt_of_lt_of_le (by decide) j.s.plan.wide) _
  have w : 1000000000000000000000000000000*j.s.Q ≤ Residual.allot j.s :=
    Nat.mul_le_mul_right _ (R.trans (Nat.le_mul_of_pos_right _ p))
  have k : Residual.allot j.s ≤ j.s.compute := by
    unfold Level.compute Residual.allot
    rw [mul_assoc j.s.plan.K,mul_assoc j.s.plan.K]
    exact Nat.le_mul_of_pos_left _ j.s.plan.positive
  have Q := stockWidth j
  unfold Level.U Level.stop Level.growing Level.process
  change _ < j.s.compute+j.s.compute ∧ j.s.compute+j.s.compute+8*j.s.Q+_ <
    j.s.compute+j.s.compute+Residual.allot j.s+9*j.s.Q+4*j.s.Q
  omega

theorem crestAge (p : j.RecoveryWindow) (s : Six.Schedule p)
    (first : p.u ≤ z+21*j.s.high)
    (after : z+2000*halfRead j.s ≤ s.summit)
    (dry : j.clearBand p.y (z+18*j.s.high) T)
    (dt : s.summit ≤ T)
    (lo : s.summit ≤ t+2*j.s.high) (up : t ≤ s.summit)
    (here : belonging j.A p.y x t) :
    j.s.U ≤ (j.data x t).core.val.age.val+8*j.s.Q := by
  have Q := stockWidth j
  have H := Span.wide j
  have hi := Damage.positive j.s
  have pre := s.above
  have started : p.u ≤ t := by rify at first lo H after hi ⊢;linarith only [first,lo,H,after,hi]
  have aa : members j.r j.h p.y t := by
    by_contra bad
    obtain ⟨r,⟨_,y,zone,_,hit⟩,rb,ur⟩ := (pre.measured t ⟨started,up⟩).2.2 bad
    have small : j.reach p.y y := by
      rw [Ten.in_I] at zone
      simp only [Bool.false_eq_true,ite_false] at zone
      unfold Stage.reach;omega
    apply dry y small r _ (rb.trans (add_le_add_left (up.trans dt) _)) hit
    rify at ur lo after H hi ⊢
    linarith only [ur,lo,after,H,hi]
  have high := pre.summit
  unfold Stage.beforeEnd at high
  have run := pre.life.during started up le_rfl
  have cost := j.body_drift (n:=2) run (by simpa using lo)
    (fun u h => (pre.measured _ ⟨started.trans h.1,h.2⟩).2.1)
  change (stateRow j.r j.h p.y s.summit s.pivot).age.val ≤
    (stateRow j.r j.h p.y t s.pivot).age.val+2*2+2 at cost
  obtain ⟨i,on,rfl⟩ := Doom.aligned (j:=j) here
  change j.s.U ≤ (stateRow j.r j.h p.y t i).age.val+8*j.s.Q
  have common := Nat.lt_of_succ_lt pre.core.inner.2
  have step := pitch_distance (n:=j.s.Q) aa.2.1 on _ common (by omega) (by omega)
  have back := pitch_distance (n:=j.s.Q) aa.2.1 common _ on (by omega) (by omega)
  omega

theorem crossPrice (j : MachineStage g) :
    1000000000000000000000000000*halfRead j.s <
    ((10000000000000000000000000000*j.s.Q:ℕ):Time)*(j.s.low/4) := by
  have pos : 0 < (j.s.Q:Time) := by exact_mod_cast (show 0 < j.s.Q by have := stockWidth j;omega)
  have hi := Damage.positive j.s
  have fast := (limits j.s).2.2.2.2
  unfold halfRead
  push_cast
  rify at fast hi pos ⊢
  nlinarith only [mul_pos pos hi,mul_le_mul_of_nonneg_left fast pos.le]

theorem beforeCrest (init : j.startBirth)
    (p : j.RecoveryWindow) (s : Six.Schedule p)
    (first : p.u ≤ z+21*j.s.high)
    (after : z+2000*halfRead j.s ≤ s.summit)
    (dry : j.clearBand p.y (z+18*j.s.high) T)
    (mem : belonging j.A p.y y T)
    (prev : ∀ c, z+21*j.s.high ≤ c → c+3*j.s.high ≤ T → ¬captures j.r j.h p.y c)
    (owners : ∀ X b, LastOwner (g:=g) j p.y X b T → b < z+2000018*j.s.high)
    (later : z+500*halfRead j.s ≤ T)
    (hot : j.s.process+4*j.s.Q < (j.data y T).core.val.age.val)
    (P : Control.D j.s → Prop) (ok : safeValue (fun x => ¬P x)) (yes : P (j.data y T)) :
    TraceBit j p.y z T s.summit P := by
  have H := Span.wide j
  have hi := Damage.positive j.s
  rcases le_total T s.summit with tD|dt
  · exact ⟨T,y,le_rfl,tD,later,le_self_add,mem,hot,yes⟩
  have paid := summitPrice init p s first after dry mem prev owners
  obtain ⟨X,b,owner⟩ := FirstInk.latest (g:=g) (j:=j) mem
  have old := owners X b owner
  obtain ⟨l,r⟩ := readRoom j
  by_contra bad
  have warm : z+18*j.s.high+10*j.s.high ≤ s.summit := by
    rify at H hi after ⊢;linarith only [H,hi,after]
  obtain ⟨_,no⟩ := Wings.crossEnd (fun x => ¬ P x) ok (by
    intro t lo up x base late
    apply Home.noLate mem owner dry (by omega) _ _ up up base late
    · rify at old lo H hi after ⊢;linarith only [old,lo,H,hi,after]
    · rify at lo H hi after ⊢;linarith only [lo,H,hi,after]) dry warm l r (by
    intro t x lo up here
    have age := crestAge p s first after dry dt lo up here
    refine ⟨Or.inr age, fun value => bad ⟨t,x,up.trans dt,up,?_,?_,here,?_,value⟩⟩
    · rify at lo H hi after ⊢;linarith only [lo,H,hi,after]
    · rify at lo H hi paid ⊢;linarith only [lo,H,hi,paid]
    · have q := stockWidth j;omega) _ le_rfl T y le_rfl (dt.trans le_self_add)
      (paid.trans_lt (add_lt_add_right (crossPrice j) _)) mem
  exact no yes

theorem bothBefore (init : j.startBirth)
    (p : j.RecoveryWindow) (s : Six.Schedule p)
    (first : p.u ≤ z+21*j.s.high)
    (after : z+2000*halfRead j.s ≤ s.summit)
    (dry : j.clearBand p.y (z+18*j.s.high) T)
    (mem : belonging j.A p.y y T)
    (prev : ∀ c, z+21*j.s.high ≤ c → c+3*j.s.high ≤ T → ¬captures j.r j.h p.y c)
    (owners : ∀ X b, LastOwner (g:=g) j p.y X b T → b < z+2000018*j.s.high)
    (later : z+500*halfRead j.s ≤ T)
    (hot : j.s.process+4*j.s.Q < (j.data y T).core.val.age.val)
    (d h : Bool) (grows : (j.data y T).core.val.growing d = true)
    (tone : (j.data y T).core.val.color = h) :
    TraceBit j p.y z T s.summit (fun x => x.core.val.growing d = true) ∧
    TraceBit j p.y z T s.summit (fun x => x.core.val.color = h) := by
  have go := beforeCrest init p s first after dry mem prev owners later hot
  constructor
  · exact go _ (by simpa only [Bool.not_eq_true] using (darkPort (s:=j.s) d)) grows
  · apply go _ _ tone
    cases h
    · simpa only [Bool.not_eq_false] using (tonePort (s:=j.s) true)
    · simpa only [Bool.not_eq_true] using (tonePort (s:=j.s) false)

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
