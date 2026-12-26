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

open Stage.RecoveryWindow Spread Impact

/-- A 30-million-Q witness still pays an entire width. -/
theorem excludes (r : MachineStage g)
    (cover : PaidRow (g:=g) r o a t)
    (base : Twelve.colony x (atCell r.A ⟨x,t⟩).toHead = o)
    (stock : Mature (atCell r.A ⟨x,t⟩) (30000000*r.s.Q))
    (past : a+r.s.high < u)
    (mem : belonging r.A o y u)
    (wait : u+oldLag r.s r.s.Q ≤ t) : False := by
  obtain ⟨k,dest,rfl⟩ := Cradle.Splice.spot mem
  let m := 30000000*r.s.Q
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
  have date : u+oldLag r.s i ≤ t :=
    le_trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) zero_le) _) wait
  have bank := Cradle.Splice.bank (Cradle.Splice.fixed r) (r.table (Sprout.funds r))
    r.orders (realClock r) (actualPurge r) inspected cover.span path stock room past date le_rfl
  exact (bank.1 u past le_rfl).1.former mem.2

theorem noLate (route : Spring.Route j e c X z x b)
    (side : v+20*j.s.high ≤ z ∨ z+1202*halfRead j.s ≤ v)
    (cap : m ≤ 30000000*j.s.Q)
    (early : b+1202*halfRead j.s ≤ v) (done : v ≤ e.v)
    (base : Twelve.colony y (atCell j.A ⟨y,v⟩).toHead = e.x)
    (old : Mature (atCell j.A ⟨y,v⟩) m) : False := by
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
  have scan : PaidRow (g:=g) j e.x a v := by
    rcases side with pre|post
    · have gap := route.gap
      have cb : c+10*j.s.high ≤ b :=
        (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans gap
      have ba : b ≤ a := by
        rify at aa early high wide ⊢
        linarith only [aa,early,high,wide]
      exact route.prePaid (cb.trans ba) done pre span
    have huge := Blank.room j
    change 4000000000000*j.s.high ≤ M at huge
    change z+1202*M ≤ v at post
    have ba : z+50*j.s.high ≤ a := by
      rify at aa huge post high ⊢
      linarith only [aa,huge,post,high]
    exact route.area.paid ba done floor span
  have cost : Mature (atCell j.A ⟨y,v⟩) (30000000*j.s.Q) :=
    ⟨old.live,old.former,old.age.trans (Nat.add_le_add_left cap _)⟩
  have gap (X : ℤ) (q : Time) (lo : w ≤ q) (hi : q ≤ w+600*(j.s.Q:Time)*j.s.high)
      (active : belonging j.A e.x X q) : False := by
    rw [mul_assoc] at hi
    exact excludes j scan base cost (sw.trans_le lo) active
      ((add_le_add_left hi _).trans pay)
  obtain ⟨Y,n,st,finish,act⟩ := firstFrom terminal endAt (.inr gap)
  exact (bw.trans_le st).not_ge (last.2.2 Y n finish act)

theorem Before.pick (f : Before j e c X z x b E) :
    ∃ q n, StockEnd j e.x b E q n ∧ q ≤ b+1202*halfRead j.s := by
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
    exact le_of_not_ge (fun late => noLate f.route
      (.inl ((add_le_add_left ht _).trans f.fee)) (m:=15000000*j.s.Q) (by omega)
      late (ht.trans f.done) home old)
  have early : d ≤ b+1202*halfRead j.s := by
    have size := Span.wide j
    have pos := Damage.positive j.s
    unfold d
    rify at size pos ⊢
    linarith only [size,pos]
  exact ⟨d,0,⟨by have := (stages j.s).1; omega,le_rfl,Or.inl rfl,
    last _ le_rfl (fun k early hit => (some ⟨k,early,hit⟩).elim)⟩,early⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Reach
