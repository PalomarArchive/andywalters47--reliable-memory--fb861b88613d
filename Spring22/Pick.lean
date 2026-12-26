module

public import Spring22.Route

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Spring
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
open Stage.Doom

open Shoulder (Pick)
theorem Route.collar (route : Route j e c X z x b) (fits : Fits (g:=g) j e scar) :
    Recent.Shield j e.x c e.v scar :=
  fits c route.recent

namespace Route
variable (route : Route j e c X z x b)
include route

theorem area : Coverage (g:=g) j e.x (z+50*j.s.high) e.v := by
  have cov := checked_from route.cluster.dry
  rw [show z+50*j.s.high = z+40*j.s.high+10*j.s.high by ring]
  exact cov

theorem coverage (lo : z+50*j.s.high ≤ u) (endAt : v ≤ e.v) :
    Coverage (g:=g) j e.x u v :=
  ⟨fun l r => route.area.paid (lo.trans l) (r.trans endAt),
    fun l r => route.area.front (lo.trans l) (r.trans endAt)⟩

theorem noLate (close : 16*z ≤ 16*b+halfRead j.s)
    (early : b+1202*halfRead j.s ≤ v) (done : v ≤ e.v)
    (base : Twelve.colony y (atCell j.A ⟨y,v⟩).toHead = e.x)
    (old : Mature (atCell j.A ⟨y,v⟩) (15000000*j.s.Q)) : False := by
  have last := route.owner
  have terminal := Sprout.stamped (Route.now e) (show 0 < j.s.Q from by have := stockWidth j;omega)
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
    change 16*z ≤ 16*b+M at close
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

theorem pick (close : 16*z ≤ 16*b+halfRead j.s) :
    ∃ q n, Pick j e.x b z e.v q n := by
  let d := max b z+250000*j.s.high
  let P (k : ℕ) := d ≤ (k:Time) ∧ ∃ y, Twelve.colony y (atCell j.A ⟨y,(k:Time)⟩).toHead = e.x ∧
    Mature (atCell j.A ⟨y,(k:Time)⟩) (15000000*j.s.Q)
  have last (q : Time) (first : d ≤ q)
      (max : ∀ k : ℕ, (k:Time) ≤ e.v → P k → (k:Time) ≤ q) : Spent (g:=g) j e.x (q+1) e.v := by
    intro v range y base old
    have eq : atCell j.A ⟨y,v⟩ = atCell j.A ⟨y,(⌊v⌋₊:Time)⟩ :=
      congrArg (fun c => (j.cell c).2.core.val) (j.gridline y v)
    have later := lt_of_add_lt_add_right (range.1.trans_lt (Nat.lt_floor_add_one v))
    rw [eq] at base old
    exact later.not_ge (max _ ((Nat.floor_le zero_le).trans range.2)
      ⟨first.trans later.le,y,base,old⟩)
  by_cases some : ∃ k : ℕ, (k:Time) ≤ e.v ∧ P k
  · obtain ⟨k,kt,p⟩ := some
    let h := Nat.findGreatest P ⌊e.v⌋₊
    have found : P h := Nat.findGreatest_spec (P:=P) (Nat.le_floor kt) p
    obtain ⟨start,y,home,old⟩ := found
    obtain ⟨n,site,eq⟩ := Cradle.Splice.writer home
    have ht : (h:Time) ≤ e.v :=
      (Nat.cast_le.mpr (Nat.findGreatest_le (P:=P) _)).trans (Nat.floor_le zero_le)
    refine ⟨h,n,site,start,?_,Or.inr ?_,last _ start ?_⟩
    · exact le_of_not_ge (fun late => route.noLate close late ht home old)
    · change y = pitch j e.x n at eq
      rw [←eq]
      exact ⟨home,old⟩
    exact fun _ le hit => Nat.cast_le.mpr (Nat.le_findGreatest (Nat.le_floor le) hit)
  have early : d ≤ b+1202*halfRead j.s := by
    have limit : 16*max b z ≤ 16*b+halfRead j.s := by
      rcases max_choice b z with h|h
      · rw [h];exact le_self_add
      rw [h];exact close
    have start := Blank.room j
    unfold d
    rify at limit start ⊢
    linarith only [limit,start,NNReal.coe_nonneg j.s.high]
  exact ⟨d,0,by have := (stages j.s).1; omega,le_rfl,early,Or.inl rfl,
    last _ le_rfl (fun k early hit => (some ⟨k,early,hit⟩).elim)⟩

theorem reserve (h : Time) (after : z+6600000000*j.s.high ≤ h) (done : h ≤ e.v) :
    Nineteen.reserve j.s j.L j.h e.x h := by
  rintro y lo hi ⟨u,near,bad⟩
  have pos := Damage.positive j.s
  have margin : z+40*j.s.high+56000001*j.s.high ≤ z+6600000000*j.s.high := by
    rify at pos ⊢;linarith only [pos]
  have bound := lt_of_add_lt_add_right ((margin.trans after).trans_lt lo)
  refine route.cluster.dry u ?_ y (bound.trans_le le_self_add) (hi.trans (add_le_add_left done _)) bad
  rw [Ten.in_I] at near
  simp only [Bool.false_eq_true,ite_false] at near
  unfold Stage.reach
  omega


end Route
end
end Gacs.Paper.Frontier.Cradle.Glass.Spring
