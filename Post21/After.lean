module

public import Post21.Route
public import Gacs.Paper.Frontier.DuetImpactPrinted

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Post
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
open Live.Desk Stage.Doom WorkBand.Loading WorkBand.Loading.Adj Stage.RecoveryWindow Spread Impact
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c : Time} {l : Fin 3} {m : ℕ} {dye : Bool}


variable {e : j.New} {d : Time} {scar : Fin 2 → ℕ}

theorem postBank (cluster : Cluster j o c t X z) (stop : b ≤ t)
    (fee : z+20*j.s.high ≤ a) (span : b ≤ a+reachSpan j.s) :
    PaidRow (g:=g) j o a b := by
  have hi := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have base : c ≤ z+8*j.s.high := by
    rcases cluster.anchor with eq|hit
    · rw [eq];exact le_self_add
    exact hit.2.1.le
  have floor : 2*j.s.high ≤ a :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 20) zero_le).trans
      (le_add_self.trans fee)
  refine ⟨floor,span,?_⟩
  intro k on x near
  have inspect {p : ℤ} (side : |p-x| ≤ (j.s.B:ℤ)) {v : Time} (date : v ∈ Set.Icc a b) :
      viewed j.A p v := by
    intro u before seen
    change v < u+j.s.high at seen
    have late : j.s.high < u := lt_of_add_lt_add_right
      ((two_mul j.s.high).symm.le.trans_lt ((floor.trans date.1).trans_lt seen))
    have guards : Fourteen.guard j.M j.h p u true := by
      apply Fourteen.cover
      rintro w lo up ⟨l,loc,hurt⟩
      change u < w+4*j.s.high at lo
      change w ≤ u+3*j.s.high at up
      have site := in_reach (o:=o) (y:=l) j on (strip_site (s:=j.s) near side loc)
      have below := date.1
      have past : c < w+8*j.s.high := by
        rify at fee below seen lo base hi ⊢
        linarith only [base,hi,fee,below,seen,lo]
      have close := (cluster.close
        ⟨site,past,up.trans (add_le_add_left (before.trans (date.2.trans stop)) _),hurt⟩).2.1
      rify at fee below seen lo close
      linarith only [close,fee,below,seen,lo]
    exact ⟨⟨fun _ small => (late.not_ge small).elim,fun _ => guards⟩,guards⟩
  have own := fun v date => inspect (p:=x) (by simp) (v:=v) date
  refine ⟨⟨j.ground,rfl,rfl,rfl,?_,?_,?_⟩,own⟩
  · exact le_self_add.trans ((two_mul _).symm.le.trans floor)
  · intro v range _
    exact own v ⟨range.1.le,range.2⟩ v le_rfl (lt_add_of_pos_right _ hi)
  intro dir v date
  apply inspect _ date
  change |Ten.shift x dir j.s.B-x| ≤ _
  cases dir <;> simp [Ten.shift,sub_eq_add_neg,add_right_comm]

end
end Gacs.Paper.Frontier.Cradle.Glass.Post
