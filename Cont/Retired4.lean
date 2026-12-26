module

public import Cont.Marked
public import Cont.ExtinctA

/-! **One call of a member under the order to retire.** The lower speed limit, per call, for the members of a retired row
(as `owed_step` of `ExtinctA` for the arm cells). A member under the order which is not frozen and stays a member runs the
plain clock of March: no paid cut, no Finish. The centre at the last age, not frozen, does not stay. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s}

/-- A member under the order which stays a member was not ended by Finish. -/
theorem order_goes_on (f : Follows i z) (m : i.center.2.kind = .member) (m' : z.kind = .member)
    (doom : (cells i).center.doomed = true) : ¬ending i := by
  have live : i.center.2.kind.live := by rw [m]; trivial
  have next : z.kind.live := by rw [m']; trivial
  rcases (f.survivor live next).2 with ⟨no,_⟩|⟨_,nt,_⟩
  · exact no
  · exact (nt (.inl doom)).elim

/-- **The centre under the order leaves at the last age**, at its first call which reads it not frozen. -/
theorem crest_leaves (f : Follows i z) (m : i.center.2.kind = .member) (doom : (cells i).center.doomed = true)
    (top : (cells i).center.age.val = s.U-1) (cold : (cells i).center.frozen.val = 0)
    (mid : (cells i).center.addr.val = center s) : z.kind ≠ .member := fun m' =>
  order_goes_on f m m' doom ⟨top,fun h => h.1 m,fun ⟨_,h⟩ => Kind.noConfusion (m.symm.trans h),.inl cold,
    fun _ d => Bool.noConfusion (doom.symm.trans d),fun _ d => Bool.noConfusion (doom.symm.trans d),fun _ _ => .inl mid⟩

/-- The counter of a member under the order which stays a member is that of the plain March. -/
theorem order_clock (f : Follows i z) (m : i.center.2.kind = .member) (m' : z.kind = .member)
    (doom : (cells i).center.doomed = true) : z.marchWait = (movement i).2 := by
  have no := order_goes_on f m m' doom
  have live : i.center.2.kind.live := by rw [m]; trivial
  have next : z.kind.live := by rw [m']; trivial
  have unpaid : ¬paidCut i := fun q => Bool.noConfusion (doom.symm.trans q.2.2.1)
  have mc : marchClock i = (movement i).2 := by rw [march_member i m,ite_eq_right unpaid]
  rw [← mc]
  obtain ⟨v,rfl⟩ := f.on next.1
  rw [put_march]
  have c : (change i).kind.live := by
    have := f.kind
    rwa [this] at next
  have go : Control.continuing i (change i) := ⟨live,c⟩
  change (if Control.continuing i (change i) then if ending i then loaded p₁ else marchClock i else _) = _
  rw [ite_eq_left go,ite_eq_right no]

/-- **One call of a member under the order**, not frozen, which stays a member. Either the counter was at one and nothing
held the member: it is one age up, with a full counter. Or the age stays, and the counter goes one down; it is set back
to 65 only by a call in its lower half at which a neighbour holds the member. -/
theorem order_march (f : Follows i z) (m : i.center.2.kind = .member) (m' : z.kind = .member)
    (doom : (cells i).center.doomed = true) (cold : (cells i).center.frozen.val = 0) :
    (i.center.2.marchWait.val = 1 ∧ mayMarch (cells i) ∧ z.core.val.age.val = (cells i).center.age.val+1 ∧
        z.marchWait.val = 132) ∨
      (¬(i.center.2.marchWait.val = 1 ∧ mayMarch (cells i)) ∧ z.core.val.age.val = (cells i).center.age.val ∧
        z.marchWait.val = if i.center.2.marchWait.val = 0 then 132
          else if i.center.2.marchWait.val ≤ 65 ∧ ¬mayMarch (cells i) then 65 else i.center.2.marchWait.val-1) := by
  have no := order_goes_on f m m' doom
  have live : i.center.2.kind.live := by rw [m]; trivial
  have next : z.kind.live := by rw [m']; trivial
  have clock := order_clock f m m' doom
  have eq := f.head next.1
  have age : z.core.val.age = (movement i).1.age := by
    rcases (f.survivor live next).2 with ⟨_,e⟩|⟨y,_⟩
    · rw [e] at eq
      have aa : z.core.val.age = ageOut i := congrArg Head.age eq
      rw [aa,ageOut,ite_eq_right (fun g => g.2 cold)]
    · exact (no y).elim
  unfold movement at age clock
  rcases march_cases (cells i) i.center.2.marchWait with ⟨c1,M,e⟩|⟨not,e1,e2⟩
  · rw [e] at age clock
    exact .inl ⟨c1,M,by rw [age]; exact (plus_age M.2.1).1,by rw [clock]; rfl⟩
  · rw [e1] at age
    exact .inr ⟨not,by rw [age],by rw [clock]; exact e2⟩

end
end Gacs.Paper.SteadyBirth
