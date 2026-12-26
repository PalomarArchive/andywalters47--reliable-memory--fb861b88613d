module

public import Cross22.Pin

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

theorem pick (route : Spring.Route j e c X z x b) (bz : b ≤ z) :
    ∃ q n, Pick j e.x z z e.v q n := by
  let d := max z z+250000*j.s.high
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
    · exact le_of_not_ge (fun late => Reach.noLate route (.inr late)
        (m:=15000000*j.s.Q) (by omega) ((add_le_add_left bz _).trans late) ht home old)
    · change y = pitch j e.x n at eq
      rw [←eq]
      exact ⟨home,old⟩
    exact fun _ le hit => Nat.cast_le.mpr (Nat.le_findGreatest (Nat.le_floor le) hit)
  have early : d ≤ z+1202*halfRead j.s := by
    have size := Span.wide j
    have pos := Damage.positive j.s
    unfold d
    rw [max_self]
    rify at size pos ⊢
    linarith only [size,pos]
  exact ⟨d,0,by have := (stages j.s).1; omega,le_rfl,early,Or.inl rfl,
    last _ le_rfl (fun k early hit => (some ⟨k,early,hit⟩).elim)⟩

open Dusk (Bulk near)

theorem late (route : Spring.Route j e c X z x b)
    (chosen : Pick j e.x z z e.v q n)
    (late : max z z+3000000000*j.s.high < q)
    (start : q+1+20000000000*j.s.high ≤ a)
    (limit : a ≤ q+1+20000000000*j.s.high+1) (done : a ≤ e.v) :
    ∃ i, Bulk j.s i ∧ (belonging j.A e.x (pitch j e.x i) a →
     8*Phase.phase j (pitch j e.x i) a < j.s.Q) := by
  have pos := Damage.positive j.s
  have old : Stock j e.x (pitch j e.x n) q (15000000*j.s.Q) := by
    rcases chosen.mark with early|old
    · rify at late early pos; linarith only [late,early,pos]
    exact old
  have ready : z+3000000000*j.s.high ≤ q :=
    (add_le_add_left (le_max_right _ _) _).trans late.le
  have floor : 1000000002*j.s.high ≤ q :=
    (mul_le_mul_of_nonneg_right (by norm_num : (1000000002:Time) ≤ 3000000000)
      zero_le).trans (le_add_self.trans ready)
  obtain ⟨s,eq⟩ := exists_add_of_le floor
  rw [add_comm] at eq
  let r := s+2*j.s.high
  have sq : s ≤ q := le_self_add.trans eq.ge
  have rq : r ≤ q := by unfold r; rify at pos eq ⊢;linarith only [pos,eq]
  have qa : q ≤ a := le_self_add.trans (le_self_add.trans start)
  have past : z+50*j.s.high ≤ s := by
    rify at ready eq pos ⊢;linarith only [ready,eq,pos]
  have warm : 2*j.s.high ≤ s :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 50) zero_le).trans (le_add_self.trans past)
  have span : a ≤ s+100000000000000*j.s.high := by
    have high := Shoulder.unit j
    rify at high limit eq pos ⊢;linarith only [high,limit,eq,pos]
  have reach := span.trans (add_le_add_right (Debit.shortReach j) _)
  have cover := route.area.paid past (qa.trans done) warm (qa.trans reach)
  have sr : s ≤ r := le_self_add
  have row := route.area.paid (past.trans sr) done (warm.trans sr)
    (reach.trans (add_le_add_left sr _))
  obtain ⟨i,bul,lt,gt⟩ := Dusk.near j chosen.site
  have site : i < j.s.Q := by unfold Bulk at bul;omega
  refine ⟨i,bul,fun mem => Frost.cold route.init row site (rq.trans qa)
    (span.trans (add_le_add_left sr _)) mem ?_⟩
  intro y close h range live
  apply False.elim
  refine Frost.excludesMore j cover old.home old.old ?_ live ?_ ?_
  · have left := range.1
    unfold r at left
    rify at left pos ⊢;linarith only [left,pos]
  · have right := range.2
    unfold r at right
    rify at eq right pos ⊢;linarith only [eq,right,pos]
  have pad : |pitch j e.x i-pitch j e.x n| ≤ 2200*(j.s.B:ℤ) := by
    change |e.x+(i:ℤ)*j.s.B-(e.x+(n:ℤ)*j.s.B)| ≤ _
    rw [add_sub_add_left_eq_sub,←sub_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    exact mul_le_mul_of_nonneg_right (by rw [abs_le];omega) (by positivity)
  calc
    _ ≤ _ := abs_sub_le y (pitch j e.x i) (pitch j e.x n)
    _ ≤ 1000000*(j.s.B:ℤ) + 2200*(j.s.B:ℤ) := add_le_add close pad
    _ = _ := by ring

open Onset (start fullHeat)

theorem hotDates (route : Spring.Route j e c X z x b)
    (chosen : Pick j e.x z z e.v q n)
    (short : z < b+5000*halfRead j.s)
    (span : b+10000000000000000*halfRead j.s ≤ e.v)
    (warm : fullHeat j e.x ⌈start j q⌉₊) :
    z ≤ (⌈start j q⌉₊:Time) ∧ (⌈start j q⌉₊:Time) ≤ z+23000000002*j.s.high ∧
      (⌈start j q⌉₊:Time) ≤ e.v := by
  have low := Nat.le_ceil (start j q)
  have high : (⌈start j q⌉₊:Time) ≤ start j q+1 := (Nat.ceil_lt_add_one zero_le).le
  have unit := Shoulder.unit j
  have size := Span.wide j
  have stop : (⌈start j q⌉₊:Time) ≤ e.v := by
    have cap := chosen.before
    unfold Onset.start at high ⊢
    rify at unit size high cap short span ⊢
    linarith only [unit,size,high,cap,short,span]
  have limit : q ≤ max z z+3000000000*j.s.high := by
    by_contra! bad
    obtain ⟨i,inside,miss⟩ := late route chosen bad low high stop
    obtain ⟨mem,heat⟩ := warm i inside
    exact heat.not_gt (miss mem)
  have lo := chosen.after
  rw [max_self] at lo limit
  refine ⟨?_,?_,stop⟩
  · unfold Onset.start at low ⊢
    rify at unit low lo ⊢
    linarith only [unit,low,lo]
  unfold Onset.start at high ⊢
  rify at unit high limit ⊢
  linarith only [unit,high,limit]

end
end Gacs.Paper.Frontier.Cradle.Glass.Cross
