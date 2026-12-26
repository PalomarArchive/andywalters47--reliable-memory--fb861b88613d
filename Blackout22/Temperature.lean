module

public import Blackout22.Flank

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Phase.Shore
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage

variable {g : Goal} {j : MachineStage g} {o x y X : ℤ} {a b t v u h r l z c : Time}
    {i m n k q D : ℕ} {e : j.New}

variable {w s p : Time}

open Spine
variable {d : Bool}

open Flank (P step cost scale_room)

theorem adjacent (ed : Strip j o d i a t) (loc : Stage.around i 300 k)
    (start : a ≤ u) (span : v = u+11000000000*j.s.high) (stop : v ≤ t)
    (left : m ≤ 1) (right : n ≤ 1)
    (first : u+6600000000*j.s.high ≤ s) (last : s ≤ v)
    (first' : u+6600000000*j.s.high ≤ z) (last' : z ≤ v)
    (here : belonging j.A o (P j o d (k+m)) s)
    (there : belonging j.A o (P j o d (k+n)) z) :
    Phase.phase j (P j o d (k+m)) s ≤ Phase.phase j (P j o d (k+n)) z + 270000000000000 := by
  have fit := (geom ed loc).1
  have rightSide := ed.right
  have bounds := loc
  unfold Stage.around at bounds
  have eq₁ : (ray j.s (P j o d k) d).place m = P j o d (k+m) := Flank.step j o d k m (by omega)
  have eq₂ : (ray j.s (P j o d k) d).place n = P j o d (k+n) := Flank.step j o d k n (by omega)
  rw [←eq₁] at here
  rw [←eq₂] at there
  rw [←eq₁,←eq₂]
  exact Phase.pairAt ed.dry ed.floor ed.spent (edgeInside j.s fit d) (geom ed loc).2
    start span stop left right first last first' last' here there

private theorem add_step {A B C n : ℕ} (a : A ≤ B+(n+1)*270000000000000)
    (b : B ≤ C+270000000000000) : A ≤ C+(n+1+1)*270000000000000 := by omega

/-- Compare observations at distinct pitches and possibly distinct dates.
Each intermediate pitch needs a single real member in the same interval. -/
theorem traverse (ed : Strip j o d i a t)
    (start : a ≤ u) (span : v = u+11000000000*j.s.high) (stop : v ≤ t)
    (first : u+6600000000*j.s.high ≤ s) (last : s ≤ v)
    (here : belonging j.A o (P j o d i) s)
    (limit : n ≤ 200) (loc : Stage.around i n k)
    (first' : u+6600000000*j.s.high ≤ z) (last' : z ≤ v)
    (there : belonging j.A o (P j o d k) z) :
    Phase.phase j (P j o d i) s ≤ Phase.phase j (P j o d k) z + (n+1)*270000000000000 := by
  have middle (m : ℕ) (range : Stage.around i 300 m) :
      ∃ p, u+6600000000*j.s.high ≤ p ∧ p ≤ v ∧ belonging j.A o (P j o d m) p := by
    have space : u+6600000000*j.s.high+4000000000*j.s.high ≤ t := by
      have h := Damage.positive j.s
      rify at span stop h ⊢;linarith only [span,stop,h]
    obtain ⟨p,_,beginAt,done,mem⟩ := later ed range (start.trans le_self_add) space
    refine ⟨p,beginAt,?_,mem⟩
    have h := Damage.positive j.s
    rify at done h span ⊢
    linarith only [done,h,span]
  unfold Stage.around at loc
  induction n generalizing k z with
  | zero =>
    have l : k = i := by omega
    subst k
    exact adjacent ed (k:=i) (by unfold Stage.around; omega) start span stop
      (m:=0) (n:=0) (by decide) (by decide) first last first' last' here there
  | succ n ih =>
    rcases lt_trichotomy k i with lt|eq|gt
    · obtain ⟨p,beg,fin,mem⟩ := middle (k+1) (by unfold Stage.around;omega)
      have one := ih (k:=k+1) (by omega) (by omega) beg fin mem
      have two := adjacent ed (k:=k) (by unfold Stage.around;omega) start span stop
        (m:=1) (n:=0) le_rfl (by decide) beg fin first' last' mem there
      exact add_step one two
    · have one := ih (k:=k) (by omega) (by omega) first' last' there
      exact add_step one (Nat.le_add_right _ _)
    obtain ⟨p,beg,fin,mem⟩ := middle (k-1) (by unfold Stage.around;omega)
    have one := ih (k:=k-1) (by omega) (by omega) beg fin mem
    have succ : k-1+1 = k := by omega
    have two := adjacent ed (k:=k-1) (by unfold Stage.around;omega) start span stop
      (m:=0) (n:=1) (by decide) le_rfl beg fin first' last' mem (by rw [succ]; exact there)
    rw [succ] at two
    exact add_step one two

theorem young (ed : Strip j o d i a t)
    (floor : a+20000000000*j.s.high ≤ s) (done : s ≤ t)
    (here : belonging j.A o (P j o d i) s)
    (hot : j.s.Q ≤ 8*Phase.phase j (P j o d i) s)
    (loc : Stage.around i 200 k) (early : s ≤ z+4200000000*j.s.high)
    (late : z ≤ s+4200000000*j.s.high) (endAt : z ≤ t)
    (there : belonging j.A o (P j o d k) z) :
    posAge j (P j o d k) z < j.s.U-1 := by
  let v := max s z
  have sv : s ≤ v := le_max_left _ _
  have zv : z ≤ v := le_max_right _ _
  have stop : v ≤ t := max_le done endAt
  have vs : v ≤ s+4200000000*j.s.high := max_le le_self_add late
  have vz : v ≤ z+4200000000*j.s.high := max_le early le_self_add
  have h := Damage.positive j.s
  have base : 11000000000*j.s.high ≤ v :=
    (mul_le_mul_of_nonneg_right (by norm_num : (11000000000:Time) ≤ 20000000000) zero_le).trans
      (le_add_self.trans (floor.trans sv))
  obtain ⟨u,span⟩ := exists_add_of_le base
  rw [add_comm] at span
  have start : a ≤ u := by rify at h floor sv span ⊢;linarith only [h,floor,sv,span]
  have first : u+6600000000*j.s.high ≤ s := by rify at h vs span ⊢;linarith only [h,vs,span]
  have first' : u+6600000000*j.s.high ≤ z := by rify at h vz span ⊢;linarith only [h,vz,span]
  have price := traverse ed start span stop first sv here le_rfl loc first' zv there
  have bound := scale_room j
  change _ ≤ min (posAge j (P j o d k) z) (j.s.U-posAge j (P j o d k) z)+_ at price
  omega

theorem paid (ed : Strip j o d i a t)
    (floor : a+20000000000*j.s.high ≤ s) (done : s ≤ t)
    (here : belonging j.A o (P j o d i) s)
    (hot : j.s.Q ≤ 8*Phase.phase j (P j o d i) s) :
    cost j o d i s t := by
  intro k loc z early late endAt there
  exact Stage.paid_young there.2 (young ed floor done here hot loc early late endAt there)

end
end Gacs.Paper.Frontier.Cradle.Glass.Phase.Shore

