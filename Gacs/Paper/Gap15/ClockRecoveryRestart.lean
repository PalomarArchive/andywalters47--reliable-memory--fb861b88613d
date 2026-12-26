module

public import Gacs.Paper.Gap15.ClockRecoveryWrap

/-! G · §17.2 → §20.2. Keep the physical column before, during and after an interrupted passage. It suffices to track membership only over the interruption. A pitch already at its decision age cannot have wrapped in that short interval. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m : ℕ} {i j : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {w r₀ : Time} {i : ℕ}


open Gap15 Fifteen



open Ballot

/-- The first full prefix may end at the capture itself. The later
passage need only start from a restored row, at its actual age. -/
structure Restart (w b a t : Time) (k : ℕ) : Prop where
  pre : b = w ∨ e.interval (seedAt j.s w) b (j.s.Q/2)
  first : w ≤ b
  back : b ≤ a
  short : a ≤ b+61000000*j.s.high
  start : e.twoWarm a e.v k
  high : e.splitVote a t k

namespace Restart
variable {e : j.Pending} (q : e.Restart w b a t k)
include q

theorem order (cost : 3*j.s.high ≤ w) :
    seedAt j.s w ≤ b ∧ a ≤ t :=
  ⟨le_self_add.trans ((seed_date cost).le.trans q.first),le_self_add.trans q.high.2.1.2.1⟩

theorem before (f : funded j.s) (room : 400000000 ≤ j.s.plan.R)
    (cost : 3*j.s.high ≤ w) (fresh : e.freshRow w)
    (on : i < j.s.Q) (date : u ∈ Set.Icc (seedAt j.s w) b) :
    member j.A (Nineteen.place j.s e.y i) u ∧
      ageAt j (Nineteen.place j.s e.y i) u < j.s.U-1 := by
  rcases q.pre with first|left
  · have g : u ∈ Set.Icc (seedAt j.s w) w := ⟨date.1,date.2.trans first.le⟩
    exact ⟨((fresh _ g).1.2.2 i on).2,
      (Nat.le_add_right _ _).trans_lt (e.freshWide room fresh g on)⟩
  have strip := e.body f left
  have paid : seedAt j.s w + j.s.high ≤ b :=
    (add_le_add le_rfl (by rw [two_mul];exact le_self_add)).trans
      ((seed_date cost).le.trans q.first)
  exact ⟨(column strip.localize on paid).live _ date, notCut strip.localize on paid _ date⟩

theorem through (f : funded j.s) (room : 400000000 ≤ j.s.plan.R)
    (cost : 3*j.s.high ≤ w) (fresh : e.freshRow w)
    (on : i < j.s.Q) (pass : MemberRun j.A (Nineteen.place j.s e.y i) b a)
    (ready : Ballot.reached j e.y a i) (date : u ∈ Set.Icc (seedAt j.s w) t) :
    member j.A (Nineteen.place j.s e.y i) u ∧
      ageAt j (Nineteen.place j.s e.y i) u < j.s.U-1 := by
  rcases le_total u b with early|late
  · exact q.before f room cost fresh on ⟨date.1,early⟩
  rcases le_total a u with after|mid
  · have strip := e.body f q.high.2.1
    have h : u ∈ Set.Icc a t := ⟨after,date.2⟩
    have paid := q.high.2.1.2.1
    exact ⟨(column strip.localize on paid).live _ h,notCut strip.localize on paid _ h⟩
  have sub : MemberRun j.A (Nineteen.place j.s e.y i) u a :=
    ⟨j.ground,mid,fun _ h => pass.live _ ⟨late.trans h.1,h.2⟩,
      fun _ h => pass.tests _ ⟨late.trans h.1,h.2⟩⟩
  refine ⟨pass.live _ ⟨late,mid⟩,?_⟩
  have := cannot_wrap sub (q.short.trans (add_le_add_left late _)) (by
    have pay := (Ballot.margin j.s room).1
    unfold Ballot.reached at ready
    omega) (q.start.ceiling room on)
  omega

/-- Before the end of the passage no pitch is in its last two ages. -/
theorem notLast (f : funded j.s) (room : 400000000 ≤ j.s.plan.R)
    (fresh : e.freshRow w)
    (on : i < j.s.Q) (pass : MemberRun j.A (Nineteen.place j.s e.y i) b a)
    (ready : Ballot.reached j e.y a i) (date : u ∈ Set.Ico (seedAt j.s w) t) :
    ageAt j (Nineteen.place j.s e.y i) u + 2 < j.s.U := by
  rcases lt_or_ge u b with early|late
  · rcases q.pre with first|left
    · have := e.freshWide room fresh ⟨date.1,early.le.trans first.le⟩ on
      change (stateRow j.r j.h e.y u i).age.val+2 < j.s.U
      omega
    exact Ballot.notLast (e.body f left).localize on u ⟨date.1,early⟩
  rcases le_total a u with after|mid
  · exact Ballot.notLast (e.body f q.high.2.1).localize on u ⟨after,date.2⟩
  have sub : MemberRun j.A (Nineteen.place j.s e.y i) u a :=
    ⟨j.ground,mid,fun _ h => pass.live _ ⟨late.trans h.1,h.2⟩,
      fun _ h => pass.tests _ ⟨late.trans h.1,h.2⟩⟩
  exact cannot_wrap sub (q.short.trans (add_le_add_left late _)) (by
    have pay := (Ballot.margin j.s room).1
    unfold Ballot.reached at ready
    omega) (q.start.ceiling room on)

end Restart

end Stage.Pending

end
end Gacs.Paper.Frontier
