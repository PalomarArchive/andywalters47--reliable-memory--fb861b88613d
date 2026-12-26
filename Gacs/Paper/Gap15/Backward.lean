module

public import Gacs.Paper.Gap15.Raised

/-! G → §15.17. The first backward step on an actual exposed member. A short incidental contact is left visible as a separate outcome. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d) {x y : ℤ} {r : Bool} {a b u v t : Time} {i k : ℕ}

open Seventeen.Locus Gap15
variable {o : ℤ}

/-- Siblinghood is evaluated on the pair of physical letters
at the same instant. -/
def contact (x : ℤ) (r : Bool) (v : Time) :=
  siblings (j.occupant x v) (j.occupant (Gap15.near j.A x r) v) r

/-- Exactly the residual case after two upper dwells of linked
history have been handled. Both endpoints become a sibling pair at
c and remain so to the left limit of b. They are no longer linked
at b. The contact lasted strictly less than two upper dwells. -/
structure ShortContact (x : ℤ) (r : Bool) (a c b : Time) : Prop where
  inside : a+2*j.A.M.P.upper < c
  duration : b < c+2*j.A.M.P.upper
  nonempty : c < b
  newly : ∃ d, a+2*j.A.M.P.upper ≤ d ∧ d < c ∧ ∀ v ∈ Set.Ioo d c, ¬j.contact x r v
  changes : switch j.A.h x c ∨ switch j.A.h (Gap15.near j.A x r) c
  holds : ∀ v ∈ Set.Ico c b, j.contact x r v
  gone : ¬j.contact x r b

theorem local_contact : localPair j.A x (Gap15.near j.A x r) (j.contact x r) := by
  intro u v z w
  change siblings (j.A.F (j.A.h x u)).toCell (j.A.F (j.A.h _ u)).toCell r ↔ _
  rw [z,w]
  rfl

/-- Gács's two directions of jump, each paying at least a quarter
of a lower dwell, or a specifically located short joint. -/
def StepBack (x : ℤ) (r : Bool) (a b : Time) :=
  (∃ u, a < u ∧ j.Raised x r u b) ∨
  (∃ u, a < u ∧ j.LostSide x r u b) ∨ ∃ c, j.ShortContact x r a c b

theorem FaceStart.rewind {j : Stage p d} (e : j.FaceStart x r a b t)
    (fund : Gap15.funded j.s)
    (age : away (j.occupant x t) (splitYears+1)) : j.StepBack x r a b := by
  rcases e.fork fund age with ⟨v,l,z,pay,hi,call,sw,grant⟩|⟨u,_,ub,pre⟩
  · exact .inl ⟨v,l,e.raised fund l z pay hi call sw grant⟩
  let d := b-2*j.A.M.P.upper
  have enough : a+2*j.A.M.P.upper+2*j.A.M.P.upper < b := by
    rw [add_assoc,←add_mul]
    norm_num
    exact e.long
  have sum : d+2*j.A.M.P.upper = b := tsub_add_cancel_of_le (le_add_self.trans enough.le)
  have room : a+2*j.A.M.P.upper < d := lt_of_add_lt_add_right (enough.trans_eq sum.symm)
  have early := le_self_add.trans_lt room
  by_cases all : ∀ v ∈ Set.Ico d b, j.contact x r v
  · obtain ⟨v,before,loss⟩ := e.jump fund age early.le sum.le all
    exact .inr (.inl ⟨v,early.trans before,loss⟩)
  push Not at all
  obtain ⟨v,h,no⟩ := all
  have earlier : v < u := lt_of_not_ge fun m => no (pre v ⟨m,h.2⟩)
  obtain ⟨c,op⟩ := (j.local_contact (x:=x) (r:=r)).entry j.ground (t:=u)
    (a:=d) (pre u ⟨le_rfl,ub⟩) ⟨v,⟨h.1,earlier.le⟩,no⟩
  obtain ⟨z,w,oldX,oldY,step,i,id₀,ic,init⟩ := op.prior
  refine Or.inr (Or.inr ⟨c,room.trans op.after,
    sum.symm.trans_lt (add_lt_add_left op.after _),op.byTime.trans_lt ub,
    ⟨i,room.le.trans id₀,ic,fun _ l => (init _ l).2.2⟩,
    step.imp (fun n => .inr ⟨z,oldX,n⟩) (fun n => .inr ⟨w,oldY,n⟩),?_,
    (e.enter.run b ⟨le_rfl,e.enter.byTime⟩).2.2⟩)
  intro v l
  rcases le_total v u with m|m
  · exact op.run v ⟨l.1,m⟩
  exact pre v ⟨m,l.2⟩

/-- The observation is the covered start delivered by the
§16.1 search. No additional movement, timer, or survival
premise is used to obtain the backward alternatives. -/
theorem backward (fund : Gap15.funded j.s)
    (start : CoveredStart j.A o x t r) (age : away (j.occupant x t) (splitYears+1)) :
    ∃ b, j.FaceStart x r (t-splitDuration j.s) b t ∧
      j.StepBack x r (t-splitDuration j.s) b := by
  obtain ⟨b,e⟩ := j.last_interval start
  exact ⟨b,e,e.rewind fund age⟩

end Stage
end
end Gacs.Paper.Frontier
