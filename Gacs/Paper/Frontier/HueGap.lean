module

public import Gacs.Paper.Frontier.DuetNoRelapse
public import Gacs.Paper.Frontier.CradleAncestor

/-! §§16.3, 21.12. The first member of a color on a clean body comes right after an empty interval of that body.
So no member of any color, and no row, from before that interval has to be followed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
open Legal Live.Parity
open Seventeen.Locus Gap15 Cradle.Splice
open Stage.Doom
open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
namespace FirstInk
variable {g : Goal} {j : MachineStage g} {o x y : ℤ} {b t z : Time} {d : Bool}

/-- The last empty interval before the first member of color d ends at most 1800Q upper dwells before it. -/
theorem first_after_gap (dry : Dry (g:=g) j o z) (init : Cradle.Splice.First j o x z d)
    (owner : LastOwner (g:=g) j o y b z) : z ≤ b+1800*(j.s.Q:Time)*j.s.high := by
  by_contra far
  rw [not_le] at far
  let M := (j.s.Q:Time)*j.s.high
  have high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have qsize := (stages j.s).1
  have wide : 3*j.s.high ≤ M :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 3 ≤ j.s.Q by omega)) zero_le
  rw [mul_assoc] at far
  change b+1800*M < z at far
  obtain ⟨v,vz⟩ := exists_add_of_le (show 502*M ≤ z by
    rify at far high wide ⊢;linarith only [far,high,wide,NNReal.coe_nonneg b])
  let u := v+2*j.s.high
  have floor : 2*j.s.high ≤ v := by
    rify at far high wide vz ⊢;linarith only [far,high,wide,vz,NNReal.coe_nonneg b]
  have after : v+j.s.high < u := by
    unfold u
    rify at high ⊢;linarith only [high]
  have uz : u < z := by
    unfold u
    rify at high wide vz ⊢;linarith only [high,wide,vz]
  have near : z+j.s.high ≤ u+512*j.s.Q*j.s.high := by
    rw [mul_assoc]
    change z+j.s.high ≤ u+512*M
    unfold u
    rify at high wide vz ⊢;linarith only [high,wide,vz]
  have span : z ≤ v+reachSpan j.s := by
    unfold reachSpan
    rw [mul_assoc]
    change z ≤ v+10000000*M
    rify at high wide vz ⊢;linarith only [high,wide,vz]
  have late : b+1200*(j.s.Q:Time)*j.s.high ≤ u := by
    rw [mul_assoc]
    change b+1200*M ≤ u
    unfold u
    rify at far high wide vz ⊢;linarith only [far,high,wide,vz]
  have scan : Survey j o v z := fun i site => ⟨dry _ le_rfl i site,floor,span⟩
  obtain ⟨base,old,_⟩ := ancestor j (Ridge.Sprout.funds j) scan init after uz near
  exact noRelapse dry init.1.1 owner x u late uz.le base
    ⟨old.live,old.former,old.age.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (by norm_num : 768 ≤ 15000000)) _)⟩

/-- Such an interval always exists. -/
theorem first_gap (dry : Dry (g:=g) j o z) (init : Cradle.Splice.First j o x z d) :
    ∃ y b, LastOwner (g:=g) j o y b z ∧ z ≤ b+1800*(j.s.Q:Time)*j.s.high := by
  obtain ⟨y,b,owner⟩ := latest init.1.1
  exact ⟨y,b,owner,first_after_gap dry init owner⟩

#print axioms first_gap
end FirstInk
end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
