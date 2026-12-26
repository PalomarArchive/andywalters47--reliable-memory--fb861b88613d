module

public import Wake22.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Shoulder.LongThreshold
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
/-- Rewind only one guarded physical column by 1200 colony widths. -/
theorem longBack (col : Seventeen.Locus.Column j.A y a t)
    (see : ∀ q ∈ Set.Icc a t, viewed j.A y q)
    (start : a+2*j.s.high ≤ u) (step : u+1200*halfRead j.s = v) (done : v ≤ t)
    (old : Stock j o y v (15000000*j.s.Q)) :
    Stock j o y u (30000000*j.s.Q) := by
  obtain ⟨p,eq⟩ := exists_add_of_le (le_add_self.trans start)
  rw [add_comm] at eq
  have ap := le_of_add_le_add_right (start.trans eq.le)
  have past : p+j.s.high < u := by
    rw [eq,two_mul]
    exact add_lt_add_right (lt_add_of_pos_right _ (Damage.positive j.s)) _
  have short : v ≤ p+reachSpan j.s := by
    rw [←step,eq,add_assoc]
    exact add_le_add_right (le_trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (by norm_num : (1200:Time) ≤ 5000000) zero_le) _) (stride_room j.s)) _
  have trim : Seventeen.Locus.Column j.A y p v := by
    refine ⟨col.ground,col.width,col.low,col.high,col.ready.trans ap,?_,?_⟩
    · exact fun _ h => col.check _ ⟨ap.trans_lt h.1,h.2.trans done⟩
    exact fun k _ h => col.other k _ ⟨ap.trans h.1,h.2.trans done⟩
  have cost : 15000000*j.s.Q+stepCost j.s ≤ lossJ j.s := by
    have := Damage.capacity j.s;unfold stepCost at *;omega
  have bank := Splice.rewind (j.table (Damage.funds j)) j.orders trim
    (fun _ h => see _ ⟨ap.trans h.1,h.2.trans done⟩) short old.home old.old cost le_rfl le_rfl
  obtain ⟨_,base,⟨hold⟩⟩ := bank u past (le_self_add.trans step.le)
  have prior := hold.older_role (j.table (Damage.funds j)) old.old
  have charge : hold.n ≤ 15000000*j.s.Q := hold.charges
  refine ⟨base,prior.live,prior.former,prior.age.trans ?_⟩
  exact Nat.add_le_add_left (by omega) _

namespace During
variable (route : Shoulder.Route j e c X z x b)
include route

theorem before (done : v ≤ e.v) (fee : v+20*j.s.high ≤ z) :
    Coverage (g:=g) j e.x b v := by
  obtain ⟨l,eq⟩ := exists_add_of_le (show 2*j.s.high ≤ c from
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans route.earlyFloor.le)
  rw [add_comm] at eq
  have dry := (route.cluster.pre done fee).dry eq.symm le_rfl
  have pos := Damage.positive j.s
  have size := Glass.Barrier.huge j
  have gap := route.gap
  apply (checked_from dry).later
  rify at pos size gap eq ⊢;linarith only [pos,size,gap,eq]

theorem later₀ (close : z+1191*halfRead j.s ≤ v)
    (early : b+1202*halfRead j.s ≤ v) (done : v ≤ e.v)
    (base : Twelve.colony y (atCell j.A ⟨y,v⟩).toHead = e.x)
    (old : Mature (atCell j.A ⟨y,v⟩) (15000000*j.s.Q)) : False := by
  have last := route.owner
  have terminal := Sprout.stamped e.cap.1.2.2 (show 0 < j.s.Q from by have := stockWidth j;omega)
  let M := (j.s.Q:Time)*j.s.high
  have high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have qsize := (stages j.s).1
  have wide : 3*j.s.high ≤ M :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 3 ≤ j.s.Q by omega)) zero_le
  change b+1202*M ≤ v at early
  obtain ⟨a,aa⟩ := exists_add_of_le (show 1190*M ≤ v by
    rify at early high wide ⊢;linarith only [early,high,wide,NNReal.coe_nonneg b])
  let w := a+2*j.s.high
  let u := w+600*M
  have floor : 2*j.s.high ≤ a := by
    rify at early high wide aa ⊢;linarith only [early,high,wide,aa,NNReal.coe_nonneg b]
  have span : v ≤ a+reachSpan j.s := by
    unfold reachSpan
    rw [mul_assoc]
    change v ≤ a+10000000*M
    rify at aa high wide ⊢;linarith only [aa,high,wide]
  have bw : b < w := by
    unfold w
    rify at aa early wide high ⊢;linarith only [aa,early,wide,high]
  have sw : a+j.s.high < w := by
    unfold w
    rify at high ⊢;linarith only [high]
  have pay : u+oldLag j.s j.s.Q ≤ v := by
    have eq : oldLag j.s j.s.Q = 533*M := by unfold oldLag M;ring
    rw [eq]
    unfold u w
    rify at wide high aa ⊢;linarith only [wide,high,aa]
  have endAt : w ≤ e.v := le_self_add.trans ((le_self_add.trans pay).trans done)
  have ba : z+50*j.s.high ≤ a := by
    have huge := Blank.room j
    change 4000000000000*j.s.high ≤ M at huge
    change z+1191*M ≤ v at close
    rify at aa early huge close high ⊢
    linarith only [aa,early,huge,close,high]
  have scan := route.area.paid ba done floor span
  have gap (X : ℤ) (q : Time) (lo : w ≤ q) (hi : q ≤ w+600*(j.s.Q:Time)*j.s.high)
      (active : belonging j.A e.x X q) : False := by
    rw [mul_assoc] at hi
    exact Impact.oldExcludes j scan base old (sw.trans_le lo) active
      (.inl ((add_le_add_left hi _).trans pay))
  obtain ⟨Y,n,st,finish,act⟩ := firstFrom terminal endAt (.inr gap)
  exact (bw.trans_le st).not_ge (last.2.2 Y n finish act)

open Cone
theorem threshold (col : Seventeen.Locus.Column j.A y a e.v)
    (see : ∀ q ∈ Set.Icc a e.v, viewed j.A y q)
    (quote : b ≤ a+585*halfRead j.s) (later : a+3000*(j.s.Q:Time)*j.s.high ≤ v)
    (done : v ≤ e.v) (base : Twelve.colony y (atCell j.A ⟨y,v⟩).toHead = e.x)
    (old : Mature (atCell j.A ⟨y,v⟩) (15000000*j.s.Q)) : False := by
  have pos := Damage.positive j.s
  have size := Glass.Barrier.huge j
  rw [mul_assoc] at later
  change a+3000*halfRead j.s ≤ v at later
  by_cases after : z+1191*halfRead j.s ≤ v
  · have fee : b+1202*halfRead j.s ≤ v := by
      rify at quote later ⊢; linarith only [quote,later,NNReal.coe_nonneg (halfRead j.s)]
    exact later₀ route after fee done base old
  obtain ⟨u,step⟩ := exists_add_of_le (show 1200*halfRead j.s ≤ v from
    (mul_le_mul_of_nonneg_right (by norm_num : (1200:Time) ≤ 3000) zero_le).trans
      (le_add_self.trans later))
  rw [add_comm] at step
  have start : a+2*j.s.high ≤ u := by
    rify at pos size step later ⊢;linarith only [pos,size,step,later]
  have early : b+1200*(j.s.Q:Time)*j.s.high ≤ u := by
    rw [mul_assoc]
    change b+1200*halfRead j.s ≤ u
    rify at pos size step later quote ⊢;linarith only [pos,size,step,later,quote]
  have fee : u+20*j.s.high ≤ z := by
    have deadline := lt_of_not_ge after
    rify at pos size step deadline ⊢;linarith only [pos,size,step,deadline]
  have stock := longBack col see start step.symm done ⟨base,old⟩
  have stop := (le_self_add.trans step.ge).trans done
  have terminal := Sprout.stamped e.cap.1.2.2 (show 0 < j.s.Q by have := stockWidth j;omega)
  exact noFurther (before route stop fee) route.owner terminal y early stop stock.home stock.old


end During
end
end Gacs.Paper.Frontier.Cradle.Glass.Shoulder.LongThreshold
