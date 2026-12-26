module

public import Gacs.Paper.Frontier.DuetLongGermGoal

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}

open Sprout
variable {τ : ℕ → Time}

/-- Slotted support. The first 44 pitches are allowed 44
different restart dates. Payment only needs a later home witness
at the pitch where the terminal charge will be read. -/
structure Stand (j : MachineStage g) (o : ℤ) (i : ℕ) (u b v t : Time) : Prop where
  first : u+j.s.high < b
  start : b ≤ v
  done : v ≤ t
  span : v ≤ u+reachSpan j.s
  scan : ∀ x, Near j.s (pitch j o i) x 700 → Seventeen.Locus.Column j.A x u t ∧
    ∀ q ∈ Set.Icc u t, viewed j.A x q
  warm : ∀ x, Near j.s (pitch j o i) x 120 → ∀ q ∈ Set.Icc b v,
    v ≤ q+12000*j.s.high → ∃ z ∈ Set.Icc b q, Warm (g:=g) j x z
  pay : ∀ x, Near j.s (pitch j o i) x 120 →
    ∃ y ∈ Set.Icc v t, y ≤ u+reachSpan j.s ∧ belonging j.A o x y

theorem Edition.closeBy (e : Edition (g:=g) j o i a w t)
    (near : Near j.s (pitch j o i) x 120) (after : a+3000*(j.s.Q:Time)*j.s.high ≤ u)
    (stop : u ≤ t) :
    ∃ y ∈ Set.Icc u t, y ≤ u+4000000000*j.s.high ∧ belonging j.A o x y := by
  obtain ⟨scan,endAt⟩ := e.slice (x:=x) (by
    obtain ⟨d,l,h⟩ := near;exact ⟨d,by omega,h⟩)
  rcases le_total t (u+4000000000*j.s.high) with l|l
  · exact ⟨t,⟨stop,le_rfl⟩,l,endAt⟩
  obtain ⟨y,r,s,b⟩ := scan.earlier (j.slice_bound (funds j)) endAt after l
  exact ⟨y,⟨r.le,s.trans l⟩,s,b⟩

theorem Edition.stand (e : Edition (g:=g) j o i a w t) (d : v ∈ Set.Icc w t) :
    ∃ u b, Stand (g:=g) j o i u b v t := by
  have high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  let M := (j.s.Q:Time)*j.s.high
  have wide : 44100*j.s.high ≤ M :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast reach_modulus j.s) zero_le
  have cut : reachSpan j.s = 10000000*M := by unfold reachSpan M;ring
  have vx := d.2
  have left := e.left
  have right := e.right
  have extendNear {x} (near : Near j.s (pitch j o i) x 120) :
      Near j.s (pitch j o i) x 700 := by
    obtain ⟨d,l,h⟩ := near;exact ⟨d,by omega,h⟩
  rcases le_total v (a+500000*M) with early|late
  · have fee : a+500000*M ≤ a+reachSpan j.s := by
      rw [cut];gcongr;norm_num
    refine ⟨a,w,e.stretch.start,d.1,d.2,early.trans fee,?_,?_,?_⟩
    · intro x near
      exact ⟨(e.stretch.sc x near).1,(e.stretch.sc x near).2.1⟩
    · intro x near q d₀ _
      have life := (e.stretch.sc _ (extendNear near)).2.2.1 w
        ⟨le_self_add.trans e.stretch.start.le,le_rfl⟩
      refine ⟨w,⟨le_rfl,d₀.1⟩,Or.inr ⟨life,Or.inr ?_⟩⟩
      obtain ⟨r,small,rfl⟩ := near
      have both := abs_le.mp small
      unfold Twelve.center at right
      have same : pitch j o i + r*j.s.B = pitch j o ((i:ℤ)+r).toNat := by
        unfold pitch Nineteen.place
        rw [Int.toNat_of_nonneg (by omega : 0 ≤ (i:ℤ)+r)]
        ring
      rw [same]
      exact e.poll _ (by omega)
    intro x near
    rcases le_total t (a+500000*M) with short|long
    · exact ⟨t,⟨d.2,le_rfl⟩,short.trans fee,(e.slice (x:=x) (by
        obtain ⟨r,l,h⟩ := near;exact ⟨r,by omega,h⟩)).2⟩
    have after : a+3000*(j.s.Q:Time)*j.s.high ≤ a+500000*M := by
      rw [mul_assoc];unfold M;gcongr;norm_num
    obtain ⟨y,range,cost,on⟩ := e.closeBy near after long
    refine ⟨y,⟨early.trans range.1,range.2⟩,?_,on⟩
    rw [cut]
    rify at wide high cost ⊢;linarith only [wide,high,cost]
  obtain ⟨u,eq⟩ := exists_add_of_le (show 5000000000*j.s.high ≤ v by
    rify at high wide late ⊢;linarith only [high,wide,late,NNReal.coe_nonneg a])
  have after : a+3000*(j.s.Q:Time)*j.s.high ≤ u := by
    rw [mul_assoc]; change a+3000*M ≤ u
    rify at high wide late eq ⊢;linarith only [high,wide,late,eq]
  let b := u+2*j.s.high
  have first : u+j.s.high < b := by unfold b;rw [two_mul,←add_assoc];exact lt_add_of_pos_right _ high
  have bv : b ≤ v := by unfold b;rify at high eq ⊢;linarith only [high,eq]
  have bound : v+4000000000*j.s.high ≤ u+reachSpan j.s := by
    rw [cut];rify at high eq wide ⊢;linarith only [high,wide,eq]
  have au := le_self_add.trans after
  refine ⟨u,b,first,bv,vx,le_self_add.trans bound,?_,?_,?_⟩
  · intro x near
    obtain ⟨col,seen,_⟩ := e.stretch.sc _ near
    exact ⟨sectionOf (j:=j) col au le_rfl,fun _ r => seen _ ⟨au.trans r.1,r.2⟩⟩
  · intro x near q r l
    obtain ⟨y,range,cost,on⟩ := e.closeBy near (after.trans (show u ≤ b from le_self_add)) (bv.trans vx)
    refine ⟨y,⟨range.1,?_⟩,Or.inr ⟨?_,Or.inl on.2⟩⟩
    · unfold b at cost
      rify at cost eq high l ⊢;linarith only [cost,eq,high,l]
    change (atCell j.A ⟨x,y⟩).kind.live
    rw [on.2];trivial
  intro x near
  obtain ⟨y,range,cost,on⟩ := e.closeBy near
    (after.trans (le_self_add.trans bv : u ≤ v)) vx
  exact ⟨y,range,cost.trans bound,on⟩

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

