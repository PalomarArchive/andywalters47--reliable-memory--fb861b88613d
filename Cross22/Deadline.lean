module

public import Cross22.Surround

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Cross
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


open Shoulder (Pick)
open Cradle.Glass.Reach (Before StockEnd)


open Stage.RecoveryWindow Spread Impact

theorem excludesNear (r : MachineStage g)
    (cover : PaidRow (g:=g) r o a t)
    (base : Twelve.colony x (atCell r.A ⟨x,t⟩).toHead = o)
    (stock : Mature (atCell r.A ⟨x,t⟩) (15000000*r.s.Q))
    (past : a+r.s.high < u)
    (mem : belonging r.A o y u)
    (short : u+7000000000*r.s.high ≤ t) (close : |y-x| ≤ 12000000*(r.s.B:ℤ)) : False := by
  obtain ⟨k,dest,rfl⟩ := Cradle.Splice.spot mem
  let m := 15000000*r.s.Q
  have loss : m ≤ 15000000*r.s.Q := le_rfl
  let f := Locus.residue r.A x t
  have here : innerAddr r.s f := (located x _).1
  obtain ⟨i,j,e⟩ := signed_reach f k
  have path : Locus.Approach r.A o x (Nineteen.place r.s o k) t j i := by
    refine ⟨base,?_,?_⟩
    · have init : x-f*r.s.B = o := base
      unfold Nineteen.place
      rw [← e,←init]
      ring
    change innerAddr r.s (f+(i:ℤ)*sign j)
    rw [e]
    unfold innerAddr
    omega
  have size : i ≤ r.s.Q := by
    unfold innerAddr at here
    cases j <;> simp [sign] at e <;> omega
  have inspected : Sight r.A (Nineteen.place r.s o k) j i a t := by
    intro n low
    have inside : innerAddr r.s ((k:ℤ)-(n:ℤ)*sign j) := by
      unfold innerAddr at here ⊢
      cases j <;> simp [sign] at e ⊢ <;> omega
    have z := cover.site inside
    rw [sub_mul,←add_sub_assoc] at z
    exact z
  have room : m+1203*i+15000000*r.s.Q ≤ lossJ r.s := by
    unfold lossJ budgetJ
    rw [show attribUnits = 846302829 by decide]
    omega
  have date : u+oldLag r.s i ≤ t := by
    have dist : i ≤ 12000000 := by
      have pos : (0:ℤ) < r.s.B := by exact_mod_cast (limits r.s).2.1
      change |Nineteen.place r.s o k - x| ≤ _ at close
      rw [show Nineteen.place r.s o k = x + (i:ℤ)*sign j*r.s.B from path.reach,add_sub_cancel_left] at close
      have mul := le_of_mul_le_mul_right (by rwa [abs_mul,abs_of_pos pos] at close :
        |(i:ℤ)*sign j| *(r.s.B:ℤ) ≤ 12000000*(r.s.B:ℤ)) pos
      cases j <;> simp [sign] at mul <;> omega
    have charge : oldLag r.s i ≤ 7000000000*r.s.high := by
      unfold oldLag
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i*533 ≤ 7000000000 by omega)) zero_le
    exact (add_le_add_right charge _).trans short
  have bank := Cradle.Splice.bank (Cradle.Splice.fixed r) (r.table (Sprout.funds r))
    r.orders (realClock r) (actualPurge r) inspected cover.span path stock room past date le_rfl
  exact (bank.1 u past le_rfl).1.former mem.2

/-- This selection records membership in the prefix itself, even
when the prefix ends earlier than the general Reach stock bound. -/
theorem prefixPick (j : MachineStage g) (e : j.New) (early : b+250000*j.s.high ≤ E) :
    ∃ q n, StockEnd j e.x b E q n ∧ q ≤ E := by
  let d := b+250000*j.s.high
  let P (k : ℕ) := d ≤ (k:Time) ∧ ∃ y, Twelve.colony y (atCell j.A ⟨y,(k:Time)⟩).toHead = e.x ∧
    Mature (atCell j.A ⟨y,(k:Time)⟩) (15000000*j.s.Q)
  have last (q : Time) (first : d ≤ q)
      (max : ∀ k : ℕ, (k:Time) ≤ E → P k → (k:Time) ≤ q) : Spent (g:=g) j e.x (q+1) E := by
    intro v range y base old
    have eq : atCell j.A ⟨y,v⟩ = atCell j.A ⟨y,(⌊v⌋₊:Time)⟩ :=
      congrArg (fun c => (j.cell c).2.core.val) (j.gridline y v)
    have later := lt_of_add_lt_add_right (range.1.trans_lt (Nat.lt_floor_add_one v))
    rw [eq] at base old
    exact later.not_ge (max _ ((Nat.floor_le zero_le).trans range.2)
      ⟨first.trans later.le,y,base,old⟩)
  by_cases some : ∃ k : ℕ, (k:Time) ≤ E ∧ P k
  · obtain ⟨k,kt,p⟩ := some
    let h := Nat.findGreatest P ⌊E⌋₊
    have found : P h := Nat.findGreatest_spec (P:=P) (Nat.le_floor kt) p
    obtain ⟨start,y,home,old⟩ := found
    obtain ⟨n,site,eq⟩ := Cradle.Splice.writer home
    have ht : (h:Time) ≤ E :=
      (Nat.cast_le.mpr (Nat.findGreatest_le (P:=P) _)).trans (Nat.floor_le zero_le)
    refine ⟨h,n,⟨site,start,Or.inr ?_,last _ start ?_⟩,?_⟩
    · change y = pitch j e.x n at eq
      rw [←eq]
      exact ⟨home,old⟩
    · exact fun _ le hit => Nat.cast_le.mpr (Nat.le_findGreatest (Nat.le_floor le) hit)
    exact ht
  exact ⟨d,0,⟨by have := (stages j.s).1; omega,le_rfl,Or.inl rfl,
    last _ le_rfl (fun k early hit => (some ⟨k,early,hit⟩).elim)⟩,early⟩

/-- A high observation at t with an available prefix ending 200H
before the strike. -/
structure Opening (j : MachineStage g) (e : j.New) (c : Time) (X : ℤ) (z : Time) (x : ℤ)
    (b E t : Time) : Prop where
  pre : Before j e c X z x b E
  date : E+200*j.s.high = z
  before : 16*b+halfRead j.s < 16*z
  start : z ≤ t
  stop : t ≤ z+23000000002*j.s.high
  done : t ≤ e.v
  hot : Onset.fullHeat j e.x t

namespace Opening
variable (f : Opening j e c X z x b E t)
include f

theorem margin : b+100000000000000*j.s.high < E := by
  have size := Span.wide j
  have pos := Damage.positive j.s
  have pre := f.before
  have date := f.date
  rify at size pos pre date ⊢
  linarith only [size,pos,pre,date]

theorem deadline (pick : StockEnd j e.x b E q n) (inPrefix : q ≤ E) :
    q+80000000000000*j.s.high < E := by
  by_contra! late
  have pos := Damage.positive j.s
  have margin := f.margin
  have gap : b+10000000002*j.s.high < q := by
    rify at pos margin late ⊢
    linarith only [pos,margin,late]
  have old : Stock j e.x (pitch j e.x n) q (15000000*j.s.Q) := by
    rcases pick.mark with early|mark
    · rify at pos gap early
      linarith only [pos,gap,early]
    exact mark
  obtain ⟨r,eq⟩ := exists_add_of_le (le_add_self.trans gap.le)
  rw [add_comm] at eq
  have base : b ≤ r := le_of_add_le_add_right (gap.le.trans eq.le)
  have span : q ≤ r+100000000000000*j.s.high := by
    rify at pos eq ⊢
    linarith only [pos,eq]
  have cover := f.pre.route.prePaid (f.pre.base.trans base) (inPrefix.trans f.pre.done)
    ((add_le_add_left inPrefix _).trans f.pre.fee) (span.trans (add_le_add_right (Debit.shortReach j) _))
  let u := r+2*j.s.high
  have date := f.date
  have start := f.start
  have stop := f.stop
  have prior : u ≤ t := by
    unfold u
    rify at pos inPrefix eq date start ⊢
    linarith only [pos,inPrefix,eq,date,start]
  have room : t ≤ u+100000000000000*j.s.high := by
    unfold u
    rify at pos late eq date stop ⊢
    linarith only [pos,late,eq,date,stop]
  obtain ⟨y,close,s,range,mem⟩ := wideObservation f.pre (u:=u) (base.trans le_self_add) f.done prior room
    f.hot pick.site
  refine excludesNear j cover old.home old.old ?_ mem ?_ close
  · have lo := range.1
    unfold u at lo
    rify at pos lo ⊢
    linarith only [pos,lo]
  have hi := range.2
  unfold u at hi
  rify at pos eq hi ⊢
  linarith only [pos,eq,hi]

end Opening
end
end Gacs.Paper.Frontier.Cradle.Glass.Cross
