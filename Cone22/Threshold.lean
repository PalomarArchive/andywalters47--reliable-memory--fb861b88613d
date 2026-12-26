module

public import Cone22.FullWait
public import Cone22.Ballot

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Cone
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
/-- Rewind only one guarded physical column by fifty colony widths. -/
theorem oneBack (col : Seventeen.Locus.Column j.A y a t)
    (see : ∀ q ∈ Set.Icc a t, viewed j.A y q)
    (start : a+2*j.s.high ≤ u) (step : u+50*halfRead j.s = v) (done : v ≤ t)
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
      (by norm_num : (50:Time) ≤ 5000000) zero_le) _) (stride_room j.s)) _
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

namespace Route
variable (route : Route j e c X z x b)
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

theorem threshold (col : Seventeen.Locus.Column j.A y a e.v)
    (see : ∀ q ∈ Set.Icc a e.v, viewed j.A y q)
    (quote : b ≤ a+585*halfRead j.s) (later : a+3000*(j.s.Q:Time)*j.s.high ≤ v)
    (done : v ≤ e.v) (base : Twelve.colony y (atCell j.A ⟨y,v⟩).toHead = e.x)
    (old : Mature (atCell j.A ⟨y,v⟩) (15000000*j.s.Q)) : False := by
  have pos := Damage.positive j.s
  have size := Glass.Barrier.huge j
  rw [mul_assoc] at later
  change a+3000*halfRead j.s ≤ v at later
  obtain ⟨u,step⟩ := exists_add_of_le (show 50*halfRead j.s ≤ v from
    (mul_le_mul_of_nonneg_right (by norm_num : (50:Time) ≤ 3000) zero_le).trans
      (le_add_self.trans later))
  rw [add_comm] at step
  have start : a+2*j.s.high ≤ u := by
    rify at pos size step later ⊢;linarith only [pos,size,step,later]
  have early : b+1200*(j.s.Q:Time)*j.s.high ≤ u := by
    rw [mul_assoc]
    change b+1200*halfRead j.s ≤ u
    rify at pos size step later quote ⊢;linarith only [pos,size,step,later,quote]
  have fee : u+20*j.s.high ≤ z := by
    have deadline := route.deadline
    rify at pos size step done deadline ⊢;linarith only [pos,size,step,done,deadline]
  have stock := oneBack col see start step.symm done ⟨base,old⟩
  have stop := (le_self_add.trans step.ge).trans done
  have terminal := Sprout.stamped (Route.now e) (show 0 < j.s.Q by have := stockWidth j;omega)
  exact noFurther (route.before stop fee) route.owner terminal y early stop stock.home stock.old

end Route
end
end Gacs.Paper.Frontier.Cradle.Glass.Cone
