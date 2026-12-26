module

public import Cont.Serve
public import Cont.Offer
public import Cont.Convert
public import Gacs.Paper.S17.WholeCall

/-! **The root of an arm: one real call of the end member of a whole row.** Pure facts on one call of the installed step
(`Control.Follows`). The input: a member at the end address of its colony on the side k, with whole-row ports
(`Stage.innerPorts`), in the growth ages, with the growth flag to k, beside an inner neighbour which is not dying.
The output has every field of `Ready` which a call writes. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control Gap15
open Gacs.Paper.Frontier
open Ten (Input)
open scoped Classical
noncomputable section
variable {s : Level} {i : Input (Control.S s)} {d : Control.D s} {k : Bool}

/-- The fields of `Ready` which the last call wrote. The others (kind, age, growth flag) are read off the row. -/
structure Written (v : Control.S s) (k : Bool) : Prop where
  fit : (Control.actor v).dying.self = false
  inner : (Control.actor v).dying.side (!k) = false
  wish : (Control.actor v).wish k = .growth k
  raw : v.2.wish k = .growth k
  deep : 1 < ((Control.actor v).depth (!k)).val
  gives : (Control.actor v).creating k = true

theorem Written.ready {v : Control.S s} (w : Written v k) (live : v.2.kind.live)
    (low : growAt s < (Control.actor v).age.val) (high : (Control.actor v).age.val ≤ stopAt s)
    (grows : (Control.actor v).growing k = true) : Ready v k :=
  ⟨live,w.fit,w.inner,w.wish,low,high,grows,.inl w.deep,w.gives⟩

/-- A whole-row call of a member before its last age is no Finish: the output is the ordinary live step with a fresh timer. -/
theorem root_plain (a : Follows i d) (m : i.center.2.kind = .member) (links : Stage.innerPorts i)
    (young : i.center.2.core.val.age.val ≠ s.U-1) :
    ∃ x, d = put (assembled i (proceed i (fresh p₁))) x := by
  have l : i.center.2.kind.live := by rw [m]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
  have free := Stage.covered_call m links
  have nc : ¬ending i := fun h => young h.1
  have t : timerOut i = some (fresh p₁) := ite_eq_right free
  have q : living i = proceed i (fresh p₁) := by unfold living; rw [t]; exact ite_eq_right nc
  have c : change i = proceed i (fresh p₁) := by rw [change,ite_eq_right l.1,ite_eq_right l.2,q]
  obtain ⟨x,e⟩ := a.on (a.remains l)
  exact ⟨x,by rw [e,c]⟩

/-- **A whole-row call leaves a member which is not dying.** -/
theorem calm_call (a : Follows i d) (m : i.center.2.kind = .member) (links : Stage.innerPorts i)
    (young : i.center.2.core.val.age.val ≠ s.U-1) : d.kind = .member ∧ d.death.dying = false := by
  obtain ⟨x,rfl⟩ := root_plain a m links young
  rw [put_kind,put_death]
  exact ⟨m,rfl⟩

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- **The root call.** -/
theorem root_call (b : Bool) (a : Follows i d) (m : i.center.2.kind = .member) (links : Stage.innerPorts i)
    (at' : (front i).center.addr.val = endAddr s k)
    (lo : growAt s < (front i).center.age.val) (hi : (front i).center.age.val ≤ stopAt s)
    (flag : (front i).center.growing k = true) (calm : (i.side (!k)).2.death.dying = false) :
    d.kind = .member ∧ Written (b,d) k := by
  have l : i.center.2.kind.live := by rw [m]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
  have young : i.center.2.core.val.age.val ≠ s.U-1 := fun c => by
    have h' : i.center.2.core.val.age.val ≤ stopAt s := hi
    have a := stop_le s
    have b := (stages s).2.2.2.2.2
    omega
  obtain ⟨x,rfl⟩ := root_plain a m links young
  have ne : ¬endCell (!k) (cells i).center.toHead := fun h => far_end s k ((index_end (x := (front i).center.toHead) at').symm.trans h)
  have pair : paired (cells i) (!k) := (links (!k)).resolve_left ne |>.1
  have on : (i.side (!k)).2.kind ≠ .vac := pair.2.2.1.1
  have w := end_wish (w := i) m at' pair lo hi flag
  have kd : (put (assembled i (proceed i (fresh p₁))) x).kind = .member := by
    rw [put_kind]
    exact m
  refine ⟨kd,?_,?_,?_,?_,?_,?_⟩
  · change (put (assembled i (proceed i (fresh p₁))) x).repair.dying.self = false
    rw [put_repair]
    rfl
  · change (put (assembled i (proceed i (fresh p₁))) x).repair.dying.side (!k) = false
    rw [put_repair]
    change (if i.center.2.kind = .vac then fun _ => false else watchStep i) (!k) = false
    rw [ite_eq_right l.1]
    unfold watchStep
    rw [ite_eq_left on]
    exact calm
  · change (put (assembled i (proceed i (fresh p₁))) x).repair.wish k = _
    rw [put_repair]
    change (if _ then Kind.latent else wishStep i k) = _
    rw [ite_eq_right (fun h => Kind.noConfusion (w.symm.trans h.1))]
    exact w
  · have e : (put (assembled i (proceed i (fresh p₁))) x).wish = wishStep i := by
      unfold put; split <;> rfl
    change (put (assembled i (proceed i (fresh p₁))) x).wish k = _
    rw [e]
    exact w
  · change 1 < ((put (assembled i (proceed i (fresh p₁))) x).repair.depth (!k)).val
    rw [put_repair]
    have r : observesRear (read i) (!k) := ⟨pair,ne⟩
    have one := (((read i).side (!k)).depth (!k)).property.1
    change 1 < (depthStep i (!k)).val
    unfold depthStep
    rw [ite_eq_left r]
    try rw [ite_eq_right (by intro h; have := h.1; simp_all)]
    change 1 < min healSpan (max 1 ((((read i).side (!k)).depth (!k)).val+1))
    have : healSpan = 43 := rfl
    omega
  · change (put (assembled i (proceed i (fresh p₁))) x).repair.creating k = true
    rw [put_repair]
    change (if i.center.2.kind.live then onFace i else (proceed i (fresh p₁)).core.val.creating) k = true
    rw [ite_eq_left l]
    unfold onFace
    rw [w]
    simp [Kind.live]

end
end Gacs.Paper.SteadyBirth
