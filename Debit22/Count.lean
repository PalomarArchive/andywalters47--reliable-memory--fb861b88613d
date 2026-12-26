module

public import Debit22.Trace

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Debit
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

open Shoulder (Pick)
open Spine.Passage.Chain


variable {m : ℕ} {S : Finset ℕ}

structure Survey (j : MachineStage g) (e : j.New) (c : Time) (X : ℤ)
    (z : Time) (x : ℤ) (b q : Time) (n : ℕ) : Prop where
  route : Spring.Route j e c X z x b
  chosen : Pick j e.x b z e.v q n
  no : ¬ShortImport j e.x b
  long : b+130*Blank.cycleCost j < e.v

def Records (j : MachineStage g) (o : ℤ) (b q w : Time) (S : Finset ℕ) : Prop :=
  ∀ i ∈ S, ∃ u v, q+1 ≤ u ∧ u ≤ b+70000000000000*halfRead j.s ∧ v ≤ w ∧ Loss j o i u v

theorem Records.later (old : Records j o b q w S) (after : w ≤ t) : Records j o b q t S := by
  intro i site
  obtain ⟨u,v,lo,hi,done,item⟩ := old i site
  exact ⟨u,v,lo,hi,done.trans after,item⟩

theorem manyCycles (long : b+130*Blank.cycleCost j < t) :
    b+80000000000000*halfRead j.s < t ∧
      b+80000000000000*halfRead j.s ≤ b+j.s.next.high := by
  have fit := Spring.fullDuration j
  have next := Blank.duration j
  have nonneg := NNReal.coe_nonneg (halfRead j.s)
  rify at fit next long ⊢
  constructor <;> linarith only [fit,next,long,nonneg]

namespace Survey
variable (f : Survey j e c X z x b q n)
include f

theorem budget : b+70000000000000*halfRead j.s < e.v ∧
    b+70000000000000*halfRead j.s ≤ b+j.s.next.high := by
  have fee : b+70000000000000*halfRead j.s ≤ b+80000000000000*halfRead j.s :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  exact ⟨fee.trans_lt (manyCycles f.long).1,fee.trans (manyCycles f.long).2⟩

/-- A loss has a real failed guard at its own pitch. The lower date
is included, although the import interval itself is open there. -/
theorem incident (event : Loss j e.x i u v) (lo : q+1 ≤ u)
    (hi : u ≤ b+70000000000000*halfRead j.s) :
    ∃ Y h, Hit j e.x c e.v Y h ∧ Y ∈ Ten.I j.s.B (pitch j e.x i) true := by
  let l := b-2*j.s.high
  have pos := Damage.positive j.s
  have gap := f.route.gap
  have size := Blank.room j
  have floor : 2*j.s.high ≤ b := (mul_le_mul_of_nonneg_right
    (by norm_num : (2:Time) ≤ 200010) zero_le).trans (le_add_self.trans gap)
  have date : l+2*j.s.high = b := tsub_add_cancel_of_le floor
  have lt : l < b := by rify at date pos ⊢; linarith only [date,pos]
  have start := f.chosen.after
  have span : l ≤ u := lt.le.trans ((le_max_left _ _).trans
    (le_self_add.trans (start.trans (le_self_add.trans lo))))
  have cost : b ≤ l+600*(j.s.Q:Time)*j.s.high := by
    rw [mul_assoc]
    change b ≤ l+600*halfRead j.s
    rify at size date pos ⊢;linarith only [size,date,pos]
  by_contra clean
  apply f.route.owner.1.2 (pitch j e.x i) l lt cost
  refine event.mark.origin f.route.init f.no le_rfl hi span ?_
  intro r time
  apply Fourteen.cover
  rintro w low high ⟨Y,side,hit⟩
  change r < w+4*j.s.high at low
  change w ≤ r+3*j.s.high at high
  change Y ∈ Ten.I j.s.B (pitch j e.x i) true at side
  have near : |Y-pitch j e.x i| ≤ 5*(j.s.B:ℤ) := by
    rw [Ten.in_I] at side
    simp only [ite_true] at side
    rw [abs_le]
    omega
  have reach : j.reach e.x Y := by
    apply Damage.in_reach j event.site
    rw [(limits j.s).1,Nat.cast_mul]
    have major : 100*5 ≤ 9*(j.s.Q:ℤ) := by have := stockWidth j;omega
    refine (mul_le_mul_of_nonneg_left near (by norm_num : (0:ℤ) ≤ 100)).trans ?_
    rw [←mul_assoc,←mul_assoc]
    exact mul_le_mul_of_nonneg_right major (by positivity)
  have early : c < w+8*j.s.high := by
    have l₀ := time.1
    rify at l₀ low gap date pos ⊢;linarith only [l₀,low,gap,date,pos]
  have done := time.2.trans (hi.trans f.budget.1.le)
  exact clean ⟨Y,w,⟨reach,early,high.trans (add_le_add_left done _),hit⟩,side⟩

theorem distance (old : Records j e.x b q w S) (left : i ∈ S) (right : k ∈ S) : k < i+21 := by
  obtain ⟨u,v,lo,hi,_,one⟩ := old i left
  obtain ⟨r,t,first,last,_,two⟩ := old k right
  obtain ⟨Y,h,hit,L⟩ := f.incident one lo hi
  obtain ⟨Z,s,other,R⟩ := f.incident two first last
  have close := ((Blank.cluster_of (e:=e) f.route.recent hit).close other).1
  have B : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  by_contra! gap
  have far : (i:ℤ)*j.s.B+21*j.s.B ≤ (k:ℤ)*j.s.B := by
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast gap) B.le
  unfold Restore.near at close
  simp only [Ten.in_I,ite_true,pitch,Nineteen.place] at L R
  omega

theorem capacity (old : Records j e.x b q w S) : S.card ≤ 21 := by
  rcases S.eq_empty_or_nonempty with empty|some
  · simp [empty]
  let i := S.min' some
  have contain : S ⊆ Finset.Ico i (i+21) := by
    intro k hk
    exact Finset.mem_Ico.mpr ⟨Finset.min'_le _ _ hk,f.distance old (S.min'_mem some) hk⟩
  have := Finset.card_le_card contain
  simpa [Nat.card_Ico] using this

theorem extend (old : Records j e.x b q w S) (event : Loss j e.x i u v)
    (after : w ≤ u) (lo : q+1 ≤ u) (hi : u ≤ b+70000000000000*halfRead j.s)
    (stop : v ≤ t) : ∃ T, Records j e.x b q t T ∧ T.card = S.card+1 := by
  have fresh : i ∉ S := by
    intro prev
    obtain ⟨a,r,first,_,done,one⟩ := old i prev
    exact no_duplicate f.route f.no f.chosen one event first (done.trans after) hi
      (hi.trans f.budget.1.le)
  refine ⟨insert i S,?_,Finset.card_insert_of_notMem fresh⟩
  intro k place
  rcases Finset.mem_insert.mp place with rfl|site
  · exact ⟨u,v,lo,hi,stop,event⟩
  exact old.later (after.trans (event.read.before.le.trans stop)) _ site

end Survey
end
end Gacs.Paper.Frontier.Cradle.Glass.Debit
