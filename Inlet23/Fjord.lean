module

public import Inlet23.FjordTrace

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Debit.Fjord
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}



variable {e : j.New} {r : Soundings.Row j e} {D : Bool}

theorem previous (init : j.startBirth) (dry : j.clearBand o a b)
    (early : a+10*j.s.high ≤ u) (stop : v ≤ b) (order : u ≤ v)
    (short : v ≤ u+100000000000000*j.s.high)
    (mem : belonging j.A o (pitch j o i) v)
    (hot : j.s.Q ≤ 9*Phase.phase j (pitch j o i) v) (site : i < j.s.Q) :
    ∃ y, |y-pitch j o i| ≤ 900000*(j.s.B:ℤ) ∧
      ∃ t ∈ Set.Icc u (u+4*j.s.high), belonging j.A o y t := by
  have seen := (Damage.checked_from dry).paid early stop ((mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans (Span.floor early))
      (short.trans (add_le_add_right (shortReach j) _))
  have check (y : ℤ) (lim : |y-pitch j o i| ≤ 1000000*(j.s.B:ℤ)) :=
    seen.check i site y (by
      rw [(limits j.s).1,Nat.cast_mul]
      have q0 : 25*1000000 ≤ (j.s.Q:ℤ) := by have := stockWidth j; omega
      exact (mul_le_mul_of_nonneg_left lim (by norm_num : (0:ℤ) ≤ 25)).trans
        (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right q0 (by positivity)))
  have read : Wide.Slice j o (pitch j o i) u v :=
    ⟨init,short,fun y _ lim => (check y lim).2⟩
  have width := broadWidth j
  obtain ⟨y,near,h,range,live,_⟩ := middleHere i read (fun y d => (check y d.2).1)
    mem order (by omega)
  exact ⟨y,near,h,range,live⟩

/-- One hit. A mark in every sector before the hit is all the prehit argument needs. -/
def Broad (j : MachineStage g) (o : ℤ) (u : Time) :=
  ∀ k, k < j.s.Q → ∀ D, sector j.s o (pitch j o k) D →
    ∃ m < j.s.Q, sector j.s o (pitch j o m) D ∧ k ≤ m+5000 ∧ m ≤ k+5000 ∧
      ∃ t ∈ Set.Icc u (u+4*j.s.high), belonging j.A o (pitch j o m) t ∧
        j.s.Q ≤ 9*Phase.phase j (pitch j o m) t

theorem within (on : n < j.s.Q) (dense : Broad j o u) :
    ∃ m < j.s.Q, |pitch j o m-pitch j o n| ≤ 5300*(j.s.B:ℤ) ∧
      ∃ t ∈ Set.Icc u (u+4*j.s.high), belonging j.A o (pitch j o m) t ∧
        j.s.Q ≤ 9*Phase.phase j (pitch j o m) t := by
  have q := stockWidth j
  let k := if j.s.Q/2 ≤ n then max n (j.s.Q/2+200) else min n (j.s.Q/2-200)
  let D := decide (n < j.s.Q/2)
  have s : sector j.s o (pitch j o k) D := by
    refine ⟨k,rfl,?_,?_⟩
    · unfold innerAddr k;split <;> omega
    · unfold D k Twelve.center
      simp only [decide_eq_true_eq]
      split <;> split <;> omega
  obtain ⟨m,ok,_,lo,hi,rest⟩ := dense k (by unfold k;split <;> omega) D s
  refine ⟨m,ok,?_,rest⟩
  change |o+(m:ℤ)*j.s.B-(o+(n:ℤ)*j.s.B)| ≤ _
  rw [add_sub_add_left_eq_sub,←sub_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [abs_le]
  have close : n ≤ k+300 ∧ k ≤ n+300 := by unfold k;split <;> omega
  omega

/-- Trace any hot return to any earlier four-dwell band in the local dry window. -/
theorem localStart (init : j.startBirth) (r : Soundings.Row j e)
    (date : u+10000*j.s.high=r.z) (dense : Broad j r.o u)
    (early : e.a+10*j.s.high ≤ w) (before : w ≤ u)
    (near : u ≤ w+90000000000000*j.s.high)
    (site : n < j.s.Q) :
    ∃ y, |y-pitch j r.o n| ≤ 1002200*(j.s.B:ℤ) ∧
      ∃ t ∈ Set.Icc w (w+4*j.s.high), belonging j.A r.o y t := by
  obtain ⟨m,on,close,v,⟨lo,hi⟩,mem,hot⟩ := within site dense
  have pos := Damage.positive j.s
  let t := u+9980*j.s.high
  have dry := Shoal.beforeHit (r:=r) (a:=t) (by
    unfold t
    rw [add_assoc,←add_mul]; norm_num; exact date)
  have vt : v ≤ t := hi.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have span : v ≤ w+100000000000000*j.s.high := by
    rify at near hi pos ⊢;linarith only [near,hi,pos]
  obtain ⟨y,yc,a,range,active⟩ := previous init dry early vt (before.trans lo) span mem hot on
  refine ⟨y,?_,a,range,active⟩
  apply (abs_sub_le y (pitch j r.o m) (pitch j r.o n)).trans
  have : (0:ℤ) ≤ j.s.B := by positivity
  omega

theorem stripFree (init : j.startBirth) (r : Soundings.Row j e)
    (date : u+10000*j.s.high=r.z) (dense : Broad j r.o u)
    (floor : e.a+90000000000000*j.s.high ≤ u)
    (beginAt : a+50000000000000*j.s.high = u) :
    Spent (g:=g) j r.o a (u+4*j.s.high) ∧
    ∀ X p, LastOwner (g:=g) j r.o X p r.T → p ≤ a := by
  have pos := Damage.positive j.s
  have first : e.a+30000000000000*j.s.high ≤ a := by
    rify at pos floor beginAt ⊢;linarith only [pos,floor,beginAt]
  constructor
  · intro t whenT y base old
    obtain ⟨n,site,whereY⟩ := Cradle.Splice.writer base
    change y = pitch j r.o n at whereY
    subst y
    obtain ⟨d,eq⟩ := exists_add_of_le (show 1000000000*j.s.high ≤ t by
      have l := whenT.1
      rify at pos first l ⊢;linarith only [pos,first,l,NNReal.coe_nonneg e.a])
    rw [add_comm] at eq
    let w := d+2*j.s.high
    have range := whenT.1
    have stop := whenT.2
    have ready : e.a+10*j.s.high ≤ d := by
      rify at pos first eq range ⊢;linarith only [pos,first,eq,range]
    have before : w ≤ u := by
      unfold w;rify at pos eq stop ⊢;linarith only [pos,eq,stop]
    have near : u ≤ w+90000000000000*j.s.high := by
      unfold w;rify at pos eq range beginAt ⊢;linarith only [pos,eq,range,beginAt]
    obtain ⟨x,dist,v,⟨lo,hi⟩,mem⟩ := localStart init r date dense
      (ready.trans (show d ≤ w from le_self_add)) before near site
    have dry := Shoal.beforeHit (r:=r) (a:=u+9980*j.s.high) (by
      rw [add_assoc,←add_mul]; norm_num;exact date)
    have cover := (Damage.checked_from dry).paid ready
      (stop.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 9980) zero_le) _))
      ((mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans (Span.floor ready)) (eq.le.trans (add_le_add_right ((mul_le_mul_of_nonneg_right
        (by norm_num : (1000000000:Time) ≤ 100000000000000) zero_le).trans (shortReach j)) _))
    exact Frost.excludesMore j cover base old
      (by unfold w at lo;rify at pos lo ⊢;linarith only [pos,lo]) mem
      (by unfold w at hi;rify at eq pos hi ⊢;linarith only [eq,pos,hi]) dist
  intro X p owner
  obtain ⟨w,eq⟩ := exists_add_of_le (show 4*j.s.high ≤ a by
    rify at first pos ⊢;linarith only [first,pos,NNReal.coe_nonneg e.a])
  rw [add_comm] at eq
  have site : 0 < j.s.Q := by have := stockWidth j;omega
  obtain ⟨y,_,t,⟨lo,hi⟩,mem⟩ := localStart init r date dense
    (by rify at first pos eq ⊢;linarith only [first,pos,eq])
    ((le_self_add.trans eq.ge).trans (le_self_add.trans beginAt.le))
    (by rify at eq pos beginAt ⊢;linarith only [eq,pos,beginAt]) site
  by_contra! late
  have last := r.owners X p owner
  apply owner.1.2 y t ((hi.trans eq.ge).trans_lt late) _ mem
  rw [mul_assoc]
  change p ≤ t+600*halfRead j.s
  have wide := Span.wide j
  rify at eq pos beginAt lo last wide date ⊢
  linarith only [eq,pos,beginAt,lo,last,wide,date]

end
end Gacs.Paper.Frontier.Cradle.Glass.Debit.Fjord
