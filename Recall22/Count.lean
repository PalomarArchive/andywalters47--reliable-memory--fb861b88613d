module

public import Recall22.Trace
public import Recall22.Window

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Recall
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


variable {S : Finset ℕ}

def Records (j : MachineStage g) (o : ℤ) (w t : Time) (S : Finset ℕ) : Prop :=
  ∀ i ∈ S, ∃ u v, w ≤ u ∧ u ≤ w+100000000000000*j.s.high ∧ v ≤ t ∧ Debit.Loss j o i u v

theorem Records.later (old : Records j o w a S) (after : a ≤ t) : Records j o w t S := by
  intro i site
  obtain ⟨u,v,lo,hi,done,item⟩ := old i site
  exact ⟨u,v,lo,hi,done.trans after,item⟩

namespace Schedule
variable (f : Schedule j e c X h r z w)
include f

/-- The initial age bound and full closed guard interval force a
real incident in this pitch's direct footprint. -/
theorem incident (event : Debit.Loss j e.x i u v) (lo : w ≤ u)
    (hi : u ≤ w+100000000000000*j.s.high) :
    ∃ Y q, Hit j e.x c e.v Y q ∧ Y ∈ Ten.I j.s.B (pitch j e.x i) true := by
  have pos := Damage.positive j.s
  by_contra clean
  have safe : ∀ p ∈ Set.Icc z (w+100000000000000*j.s.high),
      Fourteen.guard j.M j.h (pitch j e.x i) p true := by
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
      have low₀ := f.prior.trans time.1
      rify at low₀ low pos ⊢;linarith only [low₀,low,pos]
    have done := time.2.trans f.budget
    exact clean ⟨Y,w,⟨reach,early,high.trans (add_le_add_left done _),hit⟩,side⟩
  have path : Path j e.x (pitch j e.x i) z w z := ⟨f.no,le_rfl,.inl safe⟩
  have short := (mul_le_mul_of_nonneg_left hi (show (0:Time) ≤ 8 from zero_le)).trans f.short
  obtain ⟨k,cap,mark⟩ := (from_loss event).origin f.init path short hi (f.between.trans lo)
    (fun p date => safe p ⟨date.1,date.2.trans hi⟩)
  have edge := mark.edge
  have young := f.anchor.young i event.site mark.flag
  omega

theorem distance (old : Records j e.x w t S) (left : i ∈ S) (right : k ∈ S) : k < i+21 := by
  obtain ⟨u,v,lo,hi,_,one⟩ := old i left
  obtain ⟨r,t,first,last,_,two⟩ := old k right
  obtain ⟨Y,h,hit,L⟩ := f.incident one lo hi
  obtain ⟨Z,s,other,R⟩ := f.incident two first last
  have close := ((Blank.cluster_of (e:=e) f.last.recent hit).close other).1
  have B : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  by_contra! gap
  have far : (i:ℤ)*j.s.B+21*j.s.B ≤ (k:ℤ)*j.s.B := by
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast gap) B.le
  unfold Restore.near at close
  simp only [Ten.in_I,ite_true,pitch,Nineteen.place] at L R
  omega

theorem capacity (old : Records j e.x w t S) : S.card ≤ 21 := by
  rcases S.eq_empty_or_nonempty with empty|some
  · simp [empty]
  let i := S.min' some
  have contain : S ⊆ Finset.Ico i (i+21) := by
    intro k hk
    exact Finset.mem_Ico.mpr ⟨Finset.min'_le _ _ hk,f.distance old (S.min'_mem some) hk⟩
  have := Finset.card_le_card contain
  simpa [Nat.card_Ico] using this

theorem extend (old : Records j e.x w a S) (event : Debit.Loss j e.x i u v)
    (after : a ≤ u) (lo : w ≤ u) (hi : u ≤ w+100000000000000*j.s.high)
    (stop : v ≤ t) : ∃ T, Records j e.x w t T ∧ T.card = S.card+1 := by
  have fresh : i ∉ S := by
    intro prev
    obtain ⟨p,b,first,_,done,one⟩ := old i prev
    have short := (mul_le_mul_of_nonneg_left hi (show (0:Time) ≤ 8 from zero_le)).trans f.short
    refine no_duplicate f.init f.no one event f.between first (done.trans after) short hi ?_
    intro q date
    have ready : h+40*j.s.high+7*j.s.high < q := by
      have base := f.warm.trans (first.trans (one.read.before.le.trans date.1))
      have pos := Damage.positive j.s
      rify at base pos ⊢;linarith only [base,pos]
    exact (Damage.side_test f.cluster.dry event.site (x:=pitch j e.x i)
      (y:=pitch j e.x i) (by simp) (by simp) ready (date.2.trans (hi.trans f.budget))).2
  refine ⟨insert i S,?_,Finset.card_insert_of_notMem fresh⟩
  intro k place
  rcases Finset.mem_insert.mp place with rfl|site
  · exact ⟨u,v,lo,hi,stop,event⟩
  exact old.later (after.trans (event.read.before.le.trans stop)) _ site

/-- Select 22 actual exceptional departures, retaining each output
until the next window, on at most 21 directly affected pitches. -/
theorem exhausted : False := by
  let start := fun k : ℕ => w+(k:Time)*(4000000000000*j.s.high)
  have pos := Damage.positive j.s
  have count (k : ℕ) (bound : k ≤ 22) : ∃ S, Records j e.x w (start k) S ∧ S.card = k := by
    induction k with
    | zero => exact ⟨∅,by intro i site; simp at site, rfl⟩
    | succ k ih =>
      obtain ⟨S,old,total⟩ := ih (by omega)
      have lo : w ≤ start k := le_self_add
      have hi : start k ≤ w+84000000000000*j.s.high := by
        have scale : (k:Time) ≤ 21 := by exact_mod_cast (show k ≤ 21 by omega)
        have charge := mul_le_mul_of_nonneg_right scale (show 0 ≤ 4000000000000*j.s.high from zero_le)
        unfold start
        rify at charge ⊢;linarith only [charge]
      obtain ⟨y,u,v,⟨first,last⟩,item⟩ := f.departure lo hi
      obtain ⟨i,site,rfl⟩ := Cradle.Splice.spot item.here
      have event : Debit.Loss j e.x i u v :=
        ⟨site,item.called,item.here,item.gone,item.ending,item.doomed⟩
      change u ≤ start k+3014000000000*j.s.high at last
      have next : start (k+1) = start k+4000000000000*j.s.high := by
        unfold start;push_cast;ring
      have done : v ≤ start (k+1) := by
        have short : v < u+j.s.high := item.after
        rify at short last next pos ⊢;linarith only [short,last,next,pos]
      have late : u ≤ w+100000000000000*j.s.high := by
        rify at pos last hi ⊢;linarith only [pos,last,hi]
      obtain ⟨T,new,number⟩ := f.extend old event first (lo.trans first) late done
      exact ⟨T,new,by omega⟩
  obtain ⟨S,old,total⟩ := count 22 le_rfl
  have cap := f.capacity old
  omega

end Schedule
end
end Gacs.Paper.Frontier.Cradle.Glass.Recall
