module

public import Reach22.Before

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Reach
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
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Stage.Doom

open Spine Spine.Passage Spine.Passage.Chain

variable {E : Time} {D : Bool} {m : ℕ}

theorem computeFee (j : MachineStage g) : 6000*halfRead j.s < (j.s.compute:Time)*j.s.low := by
  let M := (j.s.Q:Time)*j.s.high
  have big := stockWidth j
  have large : 400000000 ≤ j.s.plan.R :=
    Stage.Pending.room_of_width j.s (Ribbon.receiver305 g).margins.smallGap
  have cap : 9000*j.s.Q < j.s.compute := by
    have p := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
    apply Nat.mul_lt_mul_of_pos_right _ (by omega)
    exact lt_of_lt_of_le (show 9000 < j.s.plan.R by omega)
      ((Nat.le_mul_of_pos_left _ j.s.plan.positive).trans (Nat.le_mul_of_pos_right _ p))
  have fee : 6000*M < (j.s.compute:Time)*j.s.low := by
    calc
      _ = 3000*(j.s.Q:Time)*(2*j.s.high) := by unfold M;ring
      _ ≤ 3000*(j.s.Q:Time)*(3*j.s.low) := mul_le_mul_of_nonneg_left
        (limits j.s).2.2.2.2 zero_le
      _ = ((9000*j.s.Q:ℕ):Time)*j.s.low := by push_cast;ring
      _ < _ := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr cap) (limits j.s).2.2.1
  exact fee

namespace Before
variable (f : Before j e c X z x b E)
include f

theorem meter (date : w+200000*j.s.high = b) (read : h ≤ E)
    (soon : h < w+(j.s.compute:Time)*j.s.low)
    (site : i < j.s.Q) (start : w ≤ t) (cone : arrives j.s k i t h) :
    Meter (a:=Ribbon.receiver305 g) j e.x i w t := by
  have route := f.route
  have entry : c+10*j.s.high ≤ w := by
    have gap := route.gap
    rify at date gap ⊢; linarith only [date,gap]
  have floor : 2*j.s.high ≤ w :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 10) zero_le).trans
      (le_add_self.trans entry)
  let o := e.x
  let a := Ribbon.receiver305 g
  have cap : ∃ n : ℕ, ⌊t⌋₊ ≤ n := ⟨_,le_rfl⟩
  obtain ⟨n,cap⟩ := cap
  induction n using Nat.strong_induction_on generalizing i t with
  | ind n less =>
    let x := pitch j o i
    obtain ⟨v,vt,sw,same,last⟩ := Thirteen.latest j.ground.regular.right
      j.ground.regular.finite x t
    by_cases step : w < v
    · have paid : Meter (a:=a) j o i w v := by
        have stop := vt.trans (cone.date.trans read)
        have view := route.prePaid (entry.trans step.le) (stop.trans f.done)
          ((add_le_add_left stop _).trans f.fee) le_self_add
        have seen := (view.check i site (pitch j e.x i) (by simp)).2 v ⟨le_rfl,le_rfl⟩
        refine route.changeAt date soon floor seen site step (cone.earlier vt) sw ?_
        intro y lo hi k on inside
        obtain ⟨m,rfl⟩ := switches_integer j.gridline sw
        have mh : m ≤ n := le_trans (Nat.le_floor vt) cap
        exact less ⌊y⌋₊ (lt_of_lt_of_le ((Nat.floor_lt zero_le).mpr hi) mh) (i:=k) (t:=y) on lo inside le_rfl
      change Twelve.origin x (j.cell (j.h x t)).2.core.val.toHead = o ∧
        (j.cell (j.h x t)).2.kind = .member →
          w+((j.cell (j.h x t)).2.core.val.age.val:Time)*j.s.low ≤ t
      change j.h x t = j.h x v at same
      rw [same]
      exact fun h => (paid h).trans vt
    have held : j.h x t = j.h x w := by
      by_contra ne
      obtain ⟨r,wr,rt,atR⟩ := change_between j.ground.regular.right start ne
      exact step (wr.trans_le (last _ rt atR))
    intro cur
    have old : belonging j.A e.x x w := by
      change Twelve.origin x (j.data x w).core.val.toHead = e.x ∧ (j.data x w).kind = .member
      unfold Stage.data
      rw [←held]
      exact cur
    have pos := Damage.positive j.s
    have size := Glass.Barrier.huge j
    refine (route.owner.1.2 x w ?_ ?_ old).elim
    · rify at date pos ⊢;linarith only [date,pos]
    rw [mul_assoc]
    change b ≤ w+600*halfRead j.s
    rify at date pos size ⊢;linarith only [date,pos,size]



theorem price (date : w+200000*j.s.high = b) (site : i < j.s.Q) (lo : b ≤ t) (done : t ≤ E)
    (here : belonging j.A e.x (pitch j e.x i) t) :
    w+(posAge j (pitch j e.x i) t:Time)*j.s.low ≤ t := by
  have fit := computeFee j
  have limit := f.early
  have size := Span.wide j
  have pos := Damage.positive j.s
  have soon : t < w+(j.s.compute:Time)*j.s.low := by
    rify at fit limit size pos date done ⊢
    linarith only [fit,limit,size,pos,date,done]
  exact f.meter date done soon site ((le_self_add.trans date.le).trans lo)
    (k:=i) (by simp [arrives]) here

theorem age (site : i < j.s.Q) (lo : b ≤ t) (done : t ≤ E)
    (here : belonging j.A e.x (pitch j e.x i) t) :
    posAge j (pitch j e.x i) t ≤ 8000*j.s.Q := by
  obtain ⟨w,date⟩ := f.route.resetDate
  have pay := f.price date site lo done here
  have limit := f.early
  have size := Span.wide j
  have ratio := (limits j.s).2.2.2.2
  have pos := Damage.positive j.s
  have bound := mul_le_mul_of_nonneg_left ratio (show (0:Time) ≤ posAge j (pitch j e.x i) t from zero_le)
  suffices (posAge j (pitch j e.x i) t:Time)*j.s.high ≤ 8000*(j.s.Q:Time)*j.s.high by
    exact_mod_cast le_of_mul_le_mul_right this pos
  unfold halfRead at limit size
  rify at pay limit size pos bound date done ⊢
  linarith only [pay,limit,size,pos,bound,date,done]

theorem young (lo : b ≤ t) (done : t ≤ E) (here : belonging j.A e.x y t) :
    posAge j y t < j.s.U-1 := by
  obtain ⟨i,on,rfl⟩ := Cradle.Splice.spot here
  have age := f.age on lo done here
  have cap := Pace.capacity j
  have scale := Wake.computeScale j.s
  have spare := Glass.half j.s
  have size := stockWidth j
  change posAge j (pitch j e.x i) t < j.s.U-1
  omega

theorem paid (lo : b ≤ t) (done : t ≤ E) (here : belonging j.A e.x y t) : j.PaidExit y t :=
  Stage.paid_young (j:=j) (x:=y) (u:=t) here.2 (f.young lo done here)

theorem tiny (site : i < j.s.Q) (lo : b ≤ t) (done : t ≤ E)
    (here : belonging j.A e.x (pitch j e.x i) t) (early : t ≤ b+4000000000000*j.s.high) :
    4*posAge j (pitch j e.x i) t+8000000000048 ≤ j.s.Q := by
  obtain ⟨w,date⟩ := f.route.resetDate
  have pay := f.price date site lo done here
  have size := Span.wide j
  have ratio := (limits j.s).2.2.2.2
  have pos := Damage.positive j.s
  have bound := mul_le_mul_of_nonneg_left ratio (show (0:Time) ≤ posAge j (pitch j e.x i) t from zero_le)
  suffices (4*(posAge j (pitch j e.x i) t:Time)+8000000000048)*j.s.high ≤ (j.s.Q:Time)*j.s.high by
    exact_mod_cast le_of_mul_le_mul_right this pos
  unfold halfRead at size
  rify at pay size pos bound date early ⊢
  linarith only [pay,size,pos,bound,date,early]

end Before
end
end Gacs.Paper.Frontier.Cradle.Glass.Reach
