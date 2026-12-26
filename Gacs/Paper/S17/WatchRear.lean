module

public import Gacs.Paper.S17.GuardDonor

/-! 17.2 → Waiting.safe. Pay the data dependencies of both Watch-dying and the rear Die reset from actual member links. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q n : ℕ} {w : Purging A}
variable {o : ℤ} {rim : Rims s} {i : ℕ}

namespace DutyLine
variable {portal : Portal s A.M} (k : DutyLine f portal o rim a d)
    (turn : i < rim.length) (ready : workingAt A o rim a i) (gap : missingAt A o rim a i)
include k turn ready

include gap
/-- The donor is supported by an actual member on its rear port
throughout the turn. The member immediately behind the donor has
actual support on both sides. -/
theorem rear_pair (l : rounds A a i ≤ b) (e : b ≤ rounds A a (i+1)) :
    let x := rim.point A o i
    let j := !rim.rightward
    let y := near A x j
    supportsAt (neighborsAt A x b) j ∧
    y ∈ rimSpace A o ∧ member A y b ∧
    guard A.M A.h y b true ∧ braced (neighborsAt A y b) := by
  have p := k.behind turn ready gap l e (n:=0) (by decide)
  have q₀ := k.behind turn ready gap l e (n:=1) (by decide)
  have z : baseAt A o (rim.behind i 0) = rim.point A o i := by
    simp [Rims.behind,Rims.point,baseAt]
  unfold rearRow at p q₀
  rw [z] at p
  obtain ⟨x₀,y₀,reach,link⟩ := p
  have sight := (k.member_life turn ready).tests b ⟨l,e⟩
  have done := sibling_support k.ground sight link (by rwa [reach])
  have site : baseAt A o (rim.behind i 1) ∈ rimSpace A o :=
    ⟨_,rim.enough turn (by decide),rfl⟩
  have check := k.inspect i turn 1 (by decide) b l e
  dsimp only
  rw [reach]
  refine ⟨done,site,y₀,check,?_⟩
  have back := Gap15.back_site A (rim.point A o i) (!rim.rightward)
  change near A (near A (rim.point A o i) (!rim.rightward)) (!(!rim.rightward)) = _ at back
  rw [reach] at back
  intro j
  left
  by_cases dir : j = !rim.rightward
  · subst j
    exact sibling_support k.ground check q₀.2.2.2 (by rw [q₀.2.2.1]; exact q₀.2.1)
  have dir' : j = !(!rim.rightward) := by
    cases m : rim.rightward <;> cases j <;> simp [m] at dir ⊢
  rw [dir']
  apply sibling_support k.ground check
  · unfold Gap15.neighborsAt
    rw [back]
    unfold Gap15.neighborsAt at link
    rw [reach] at link
    exact Thirteen.swap _ _ _ link
  rwa [back]

/-- Watch-dying behind a donor can only see an old announcement
during the first four upper periods. The rear is itself sheltered
by the next member and the donor. -/
theorem rear_clear (watch : liveWatch A) (l : preparedAt A a i ≤ b)
    (e : b ≤ testedUntil A a i) :
    (A.F (A.h (rim.point A o i) b)).dying.side (!rim.rightward) = false := by
  let x := rim.point A o i
  let j := !rim.rightward
  let y := near A x j
  have first := earlier A a (Nat.le_succ i)
  have life : MemberRun A y (rounds A a i) (rounds A a (i+1)) :=
    ⟨k.ground,first,fun _ h => (k.rear_pair turn ready gap h.1 h.2).2.2.1,
      fun _ h => (k.rear_pair turn ready gap h.1 h.2).2.2.2.1⟩
  have near₀ := k.member_life turn ready
  have late := (turn_range A a i l e).2
  rw [preparedAt,show (4:Time)=2+2 by norm_num, add_mul,←add_assoc] at l
  obtain ⟨u,au,ub,lag,w₀⟩ := face_read near₀.run (le_self_add.trans l) late
  have u₁ := ub.trans late
  have read := (watch (atTime A.h u) x _ w₀ (near₀.active ⟨au.trans ub,late⟩) j).2
  have pairs := k.rear_pair turn ready gap au u₁
  have inView : (view A.M.L A.F A.M.B (atTime A.h u) x).adjacent j := pairs.1.1.1
  have seen := (location A.M.L A.F inView).2.2
  have present : ((view A.M.L A.F A.M.B (atTime A.h u) x).side j).kind ≠ .vac :=
    pairs.1.1.2.2.1.1
  rw [read,observeDeath,watchDying]
  dsimp only
  split
  · rw [seen]
    show (A.F (A.h y u)).dying.self = false
    obtain ⟨v,av,vu,_,w₁⟩ := face_read life.run (le_of_add_le_add_right (l.trans lag.le)) u₁
    have back := k.rear_pair turn ready gap av (vu.trans u₁)
    exact k.life.reset (atTime A.h v) y _ w₁ back.2.2.1 pairs.2.2.1 back.2.2.2.2
  contradiction

end DutyLine

end
end Gacs.Paper.Seventeen
