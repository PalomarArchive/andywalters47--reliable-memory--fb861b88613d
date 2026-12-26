module

public import Recent22.Meter

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Recent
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

namespace Clock
variable (seed : Clock j o b t s)
include seed

theorem late : 4*j.s.high < b :=
  (mul_lt_mul_of_pos_right (by norm_num : (4:Time) < 200000) (Damage.positive j.s)).trans_le
    (le_add_self.trans seed.date.le)

theorem coverage (start : s ≤ u) (stop : v ≤ t) :
    Coverage (g:=g) j o u v :=
  ⟨fun low high => seed.area.paid (start.trans low) (high.trans stop),
    fun low high => seed.area.front (start.trans low) (high.trans stop)⟩

theorem view (low : s ≤ u) (high : u ≤ t) (on : i < j.s.Q) :
    viewed j.A (pitch j o i) u :=
  ((seed.area.paid low high (seed.floor.trans low) le_self_add).check i on _ (by simp)).2
    u ⟨le_rfl,le_rfl⟩

theorem price (stock : LastStock (g:=g) j o b t q n) :
    s+100002*j.s.high ≤ q ∧ q ≤ s+reachSpan j.s ∧
    q+3015000000000*j.s.high < s+(j.s.compute:Time)*j.s.low ∧
    100000*j.s.high ≤ 600*(j.s.Q:Time)*j.s.high := by
  let M := (j.s.Q:Time)*j.s.high
  have big := stockWidth j
  have wide : 4000000000000*j.s.high ≤ M := mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 4000000000000 ≤ j.s.Q by omega)) zero_le
  have old : oldLag j.s j.s.Q = 533*M := by unfold oldLag M;ring
  have large : 400000000 ≤ j.s.plan.R :=
    Stage.Pending.room_of_width j.s (Ribbon.receiver305 g).margins.smallGap
  have cap : 3000*j.s.Q < j.s.compute := by
    have p := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
    apply Nat.mul_lt_mul_of_pos_right _ (by omega)
    exact lt_of_lt_of_le (show 3000 < j.s.plan.R by omega)
      ((Nat.le_mul_of_pos_left _ j.s.plan.positive).trans (Nat.le_mul_of_pos_right _ p))
  have fee : 2000*M < (j.s.compute:Time)*j.s.low := by
    calc
      _ = 1000*(j.s.Q:Time)*(2*j.s.high) := by unfold M;ring
      _ ≤ 1000*(j.s.Q:Time)*(3*j.s.low) := mul_le_mul_of_nonneg_left
        (limits j.s).2.2.2.2 zero_le
      _ = ((3000*j.s.Q:ℕ):Time)*j.s.low := by push_cast;ring
      _ < _ := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr cap) (limits j.s).2.2.1
  have hi := stock.before
  have lo := stock.after
  rw [old] at hi
  have date := seed.date
  rw [reachSpan,mul_assoc 10000000,mul_assoc 600]
  change _ ∧ _ ≤ s+10000000*M ∧ _ ∧ _ ≤ 600*M
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  refine ⟨?_,?_,?_,?_⟩ <;> rify at pos wide date hi lo fee ⊢ <;>
    linarith only [pos,wide,date,hi,lo,fee]



theorem noRelapse (owner : LastOwner (g:=g) j o x b t) {y : ℤ}
    (terminal : belonging j.A o y t) (z : ℤ) (v : Time)
    (early : b+1200*(j.s.Q:Time)*j.s.high ≤ v) (done : v ≤ t)
    (base : Twelve.colony z (atCell j.A ⟨z,v⟩).toHead = o)
    (old : Mature (atCell j.A ⟨z,v⟩) (15000000*j.s.Q)) : False := by
  have last := owner
  let M := (j.s.Q:Time)*j.s.high
  have high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have qsize := (stages j.s).1
  have wide : 3*j.s.high ≤ M :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 3 ≤ j.s.Q by omega)) zero_le
  rw [mul_assoc] at early
  change b+1200*M ≤ v at early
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
  have endAt : w ≤ t := le_self_add.trans ((le_self_add.trans pay).trans done)
  have ba : b ≤ a := by
    rify at aa early wide high ⊢;linarith only [aa,early,wide,high]
  have scan := seed.area.paid (le_self_add.trans (seed.date.le.trans ba)) done floor span
  have gap (X : ℤ) (q : Time) (lo : w ≤ q) (hi : q ≤ w+600*(j.s.Q:Time)*j.s.high)
      (active : belonging j.A o X q) : False := by
    rw [mul_assoc] at hi
    exact Impact.oldExcludes j scan base old (sw.trans_le lo) active
      (.inl ((add_le_add_left hi _).trans pay))
  obtain ⟨Y,n,st,finish,act⟩ := firstFrom terminal endAt (.inr gap)
  exact (bw.trans_le st).not_ge (last.2.2 Y n finish act)

variable (src : LastOwner (g:=g) j o x b t) (row : cohort j.r j.h o t)
include src row

theorem swept (floor : 4*j.s.high < b)
    (date : b+oldLag j.s j.s.Q ≤ v) (done : v ≤ t)
    (base : Twelve.colony X (atCell j.A ⟨X,v⟩).toHead = o) :
    ¬Mature (atCell j.A ⟨X,v⟩) (15000000*j.s.Q) := by
  have owner := src
  rcases le_total (b+1200*(j.s.Q:Time)*j.s.high) v with late|early
  · exact seed.noRelapse src (Sprout.stamped row (show 0 < j.s.Q by have := (stages j.s).1;omega))
      X v late done base
  intro old
  have fee : 2*j.s.high ≤ b :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans floor.le
  obtain ⟨u,eq⟩ := exists_add_of_le fee
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have warm : 2*j.s.high ≤ u := by rify at floor eq ⊢;linarith only [floor,eq]
  have paid : u+j.s.high < b := by rify at eq pos ⊢;linarith only [eq,pos]
  have span : v ≤ u+reachSpan j.s := by
    have bound : j.s.high ≤ (j.s.Q:Time)*j.s.high := le_mul_of_one_le_left zero_le
      (by exact_mod_cast (show 1 ≤ j.s.Q by have := (stages j.s).1;omega))
    unfold reachSpan
    rw [mul_assoc] at early ⊢
    rify at bound early eq pos ⊢
    linarith only [bound,early,eq,pos]
  have low : s ≤ u := by
    have date₀ := seed.date
    rify at date₀ pos eq ⊢;linarith only [date₀,pos,eq]
  have survey := seed.area.paid low done warm span
  exact Impact.oldExcludes j survey base old paid owner.1.1 (.inl date)

theorem lastStock (floor : 4*j.s.high < b) :
    ∃ q n, LastStock (g:=g) j o b t q n := by
  let P (k : ℕ) := b ≤ (k:Time) ∧ ∃ y, Twelve.colony y (atCell j.A ⟨y,(k:Time)⟩).toHead = o ∧
    Mature (atCell j.A ⟨y,(k:Time)⟩) (15000000*j.s.Q)
  have last (q : Time) (first : b ≤ q)
      (max : ∀ k : ℕ, (k:Time) ≤ t → P k → (k:Time) ≤ q) : Spent (g:=g) j o (q+1) t := by
    intro v range y base old
    have eq : atCell j.A ⟨y,v⟩ = atCell j.A ⟨y,(⌊v⌋₊:Time)⟩ :=
      congrArg (fun c => (j.cell c).2.core.val) (j.gridline y v)
    have later := lt_of_add_lt_add_right (range.1.trans_lt (Nat.lt_floor_add_one v))
    rw [eq] at base old
    exact later.not_ge (max _ ((Nat.floor_le zero_le).trans range.2)
      ⟨first.trans later.le,y,base,old⟩)
  by_cases some : ∃ k : ℕ, (k:Time) ≤ t ∧ P k
  · obtain ⟨k,kt,p⟩ := some
    let h := Nat.findGreatest P ⌊t⌋₊
    have found : P h := Nat.findGreatest_spec (P:=P) (Nat.le_floor kt) p
    obtain ⟨start,y,home,old⟩ := found
    obtain ⟨n,site,eq⟩ := Cradle.Splice.writer home
    have ht : (h:Time) ≤ t :=
      (Nat.cast_le.mpr (Nat.findGreatest_le (P:=P) _)).trans (Nat.floor_le zero_le)
    refine ⟨h,n,site,start,?_,Or.inr ?_,last _ start ?_⟩
    · exact le_of_not_ge (fun late => seed.swept src row floor late ht home old)
    · change y = pitch j o n at eq
      rw [←eq]
      exact ⟨home,old⟩
    exact fun _ le hit => Nat.cast_le.mpr (Nat.le_findGreatest (Nat.le_floor le) hit)
  exact ⟨b,0,by have := (stages j.s).1; omega,le_rfl,le_self_add,Or.inl rfl,
    last _ le_rfl (fun k early hit => (some ⟨k,early,hit⟩).elim)⟩


end Clock

end
end Gacs.Paper.Frontier.Cradle.Glass.Recent
