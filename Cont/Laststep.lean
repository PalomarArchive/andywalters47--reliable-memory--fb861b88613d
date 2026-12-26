module

public import Cont.Retired4
public import Cont.RowclockB

/-! **One call of a member at its last age.** It goes on to age 0 (Finish), or it stays at the last age; in the second case the retire bit
is cleared if a matched neighbour has age 0 already, and the counter goes down if the cut is safe. So a member at the last age, not
frozen, with a safe cut, and with a bit which is clear or will be cleared, crosses within 136 calls. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Control
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s}

theorem last_step (f : Follows i z) (m : i.center.2.kind = .member) (m' : z.kind = .member)
    (top : (cells i).center.age.val = s.U-1) (cold : (cells i).center.frozen.val = 0) :
    z.core.val.age.val = 0 ∨ (z.core.val.age.val = s.U-1 ∧ ¬ending i ∧ z.core.val.doomed = headDoom i ∧ z.marchWait = marchClock i) := by
  have live : i.center.2.kind.live := by rw [m]; trivial
  have next : z.kind.live := by rw [m']; trivial
  have eq := f.head next.1
  rcases (f.survivor live next).2 with ⟨no,e⟩|⟨_,_,e⟩
  · right
    rw [e] at eq
    have aa : z.core.val.age = ageOut i := congrArg Head.age eq
    have dd : z.core.val.doomed = if decision i then i.center.2.result.doomed else headDoom i := congrArg Head.doomed eq
    have cut' : atCut i := top
    refine ⟨?_,no,?_,?_⟩
    · rw [aa,ageOut,ite_eq_right (fun g => g.2 cold)]
      unfold movement
      rcases march_cases (cells i) i.center.2.marchWait with ⟨_,M,_⟩|⟨_,e1,_⟩
      · have := M.2.1; omega
      · rw [e1]; exact top
    · rw [dd,ite_eq_right (fun g => g.2.1 cut')]
    · obtain ⟨v,rfl⟩ := f.on next.1
      rw [put_march]
      have c : (change i).kind.live := by
        have := f.kind
        rwa [this] at next
      have go : Control.continuing i (change i) := ⟨live,c⟩
      change (if Control.continuing i (change i) then if ending i then loaded p₁ else marchClock i else _) = _
      rw [ite_eq_left go,ite_eq_right no]
  · left
    rw [e] at eq
    have aa : z.core.val.age = zeroAge s := congrArg Head.age eq
    rw [aa]
    rfl

/-- The calls a member at the last age still needs, with one call to clear the retire bit. -/
def lastWork (y : Control.D s) : ℕ :=
  if y.kind = .member ∧ y.core.val.age.val+1 = s.U then (if y.core.val.doomed = true then 135 else marchLeft y.marchWait) else 0

theorem lastWork_le (y : Control.D s) : lastWork y ≤ 135 := by
  have := (march_range y.marchWait).2
  have p : p₁ = 132 := rfl
  unfold lastWork
  split_ifs <;> omega

/-- **The work goes down at each call.** -/
theorem last_work (f : Follows i z) (m : i.center.2.kind = .member)
    (top : (cells i).center.age.val = s.U-1) (cold : (cells i).center.frozen.val = 0)
    (clear : (cells i).center.doomed = true → relief i ∨ (cells i).center.addr.val = center s) (safe : safeCut i) :
    lastWork z = 0 ∨ lastWork z < lastWork i.center.2 := by
  have U4 : 4*s.Q ≤ s.U := le_add_self
  have Q3 := (stages s).1
  have p : p₁ = 132 := rfl
  have cut' : atCut i := top
  by_cases m' : z.kind = .member
  swap
  · left
    exact ite_eq_right (fun h => m' h.1)
  rcases last_step f m m' top cold with z0|⟨za,no,zd,zm⟩
  · left
    exact ite_eq_right (fun h => by have := h.2; omega)
  replace clear : (cells i).center.doomed = true → relief i := fun q => (clear q).resolve_right fun mid =>
    no ⟨cut',fun h => h.1 m,fun ⟨_,h⟩ => Kind.noConfusion (m.symm.trans h),.inl cold,safe,
      fun _ h => Bool.noConfusion (q.symm.trans h),fun _ _ => .inl mid⟩
  right
  have zi : lastWork i.center.2 = if (cells i).center.doomed = true then 135 else marchLeft i.center.2.marchWait :=
    ite_eq_left ⟨m,show (cells i).center.age.val+1 = s.U by omega⟩
  have zz : lastWork z = if z.core.val.doomed = true then 135 else marchLeft z.marchWait := ite_eq_left ⟨m',by omega⟩
  have phase : ¬doomPhase s (cells i).center.age.val := fun h => by have := h.2.2; omega
  have hd : headDoom i = false := by
    rw [headDoom,ite_eq_right phase]
    split_ifs with h
    · rfl
    · cases q : (cells i).center.doomed
      · rfl
      · exact (h ⟨m,.inr (.inl (clear q))⟩).elim
  rw [zi,zz,zd,hd,ite_eq_right Bool.false_ne_true]
  have r1 := (march_range z.marchWait).2
  by_cases q : (cells i).center.doomed = true
  · rw [ite_eq_left q]; omega
  · rw [ite_eq_right q]
    have q' : (cells i).center.doomed = false := by simpa using q
    have paid : paidCut i := ⟨cut',m,q',cold,safe⟩
    have w1 : i.center.2.marchWait.val ≠ 1 := fun h => no ⟨cut',fun h => h.1 m,fun ⟨_,h⟩ => Kind.noConfusion (m.symm.trans h),.inl cold,safe,
      fun _ _ => h,fun _ h => absurd h q⟩
    rw [zm,march_member i m,ite_eq_left paid]
    have ml : ∀ w : Counter p₁, marchLeft w = if w.val = 0 then 133 else w.val := fun _ => rfl
    rw [ml,ml]
    have ws : (waitStep true i.center.2.marchWait).2.val =
        if i.center.2.marchWait.val = 0 then 132 else i.center.2.marchWait.val-1 := by
      unfold waitStep
      split_ifs <;> simp_all [loaded]
    rw [ws]
    by_cases w0 : i.center.2.marchWait.val = 0
    · rw [ite_eq_left w0,ite_eq_left w0,ite_eq_right (by decide)]; decide
    · rw [ite_eq_right w0,ite_eq_right w0,ite_eq_right (by omega)]; omega

end
end Gacs.Paper.SteadyBirth
