module

public import Chan.Serve
public import Cont.Root

/-! **The root of a channel arm: one real call of the end member of a whole row**, as `Cont.Root` for growth arms. The input ages are 1 to
`compute`. No growth flag is needed, and the growth ages lie above. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Chan
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control Gap15
open Gacs.Paper.Frontier
open Ten (Input)
open scoped Classical
noncomputable section
variable {s : Level} {i : Input (Control.S s)} {d : Control.D s} {k : Bool}

/-- Each inner side of a member shows its sibling member, in one period or across the turn. -/
def bound (i : Input (Control.S s)) : Prop := ∀ r, endCell r (cells i).center.toHead ∨ (paired (cells i) r ∧ (i.side r).2.kind = .member)

/-- `Stage.covered_call` under this weaker condition. -/
theorem bound_call (m : i.center.2.kind = .member) (links : bound i) : ¬charged i := by
  rintro (q|⟨r,q⟩|⟨r,q,d,_⟩|⟨_,r,q⟩|⟨_,r,g,q⟩|⟨⟨r,q⟩,_⟩|timeout)
  · exact q.1 m
  · exact Kind.noConfusion (m.symm.trans q.1.1)
  · rcases links r with endc|ok
    · exact purge_member i m d (Or.inl ⟨m,endc⟩)
    exact q ⟨ok.1,fun _ => ok.2⟩
  · rcases links r with endc|ok
    · exact q.2.2 (Or.inl ⟨m,endc⟩)
    exact q.2.1 ok.1
  · have l := q.1.2.2.1.1
    rw [Fourteen.intended,q.1.2.2.2.1] at l
    change stronger r (Fourteen.ext g (!r)) i.center.2.kind at l
    rw [m] at l
    cases g <;> cases r <;> simp [stronger,Fourteen.ext,Kind.strength] at l
  · exact Kind.noConfusion (m.symm.trans q)
  exact (timeout.1.2.1 m).elim

/-- What a bound member writes, before or at its last age. -/
theorem bound_writes (a : Follows i d) (m : i.center.2.kind = .member) (links : bound i) :
    ∃ x, d = put (assembled i (if ending i then finish i (fresh p₁) else proceed i (fresh p₁))) x := by
  have l : i.center.2.kind.live := by rw [m]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
  have t : timerOut i = some (fresh p₁) := ite_eq_right (bound_call m links)
  have q : living i = if ending i then finish i (fresh p₁) else proceed i (fresh p₁) := by unfold living; rw [t]
  have c : change i = if ending i then finish i (fresh p₁) else proceed i (fresh p₁) := by
    rw [change,ite_eq_right l.1,ite_eq_right l.2,q]
  obtain ⟨x,e⟩ := a.on (a.remains l)
  exact ⟨x,by rw [e,c]⟩

/-- **A bound member which stays a member is not dying.** -/
theorem calm_call (a : Follows i d) (m : i.center.2.kind = .member) (links : bound i) (stays : d.kind = .member) :
    d.death.dying = false := by
  obtain ⟨x,rfl⟩ := bound_writes a m links
  rw [put_kind] at stays
  rw [put_death]
  change (if ending i then finish i (fresh p₁) else proceed i (fresh p₁)).kind = .member at stays
  change (if ending i then finish i (fresh p₁) else proceed i (fresh p₁)).death.dying = false
  split at stays
  · rename_i e
    rw [ite_eq_left e]
    unfold finish at stays ⊢
    split at stays
    · exact Kind.noConfusion stays
    · rename_i t
      rw [ite_eq_right t]
      rfl
  · rename_i e
    rw [ite_eq_right e]
    rfl

/-- The fields of `Ready` which the last call wrote. -/
structure Written (v : Control.S s) (k : Bool) : Prop where
  fit : (Control.actor v).dying.self = false
  inner : (Control.actor v).dying.side (!k) = false
  wish : (Control.actor v).wish k = .channel k
  raw : v.2.wish k = .channel k
  deep : 1 < ((Control.actor v).depth (!k)).val
  gives : (Control.actor v).creating k = true

theorem Written.ready {v : Control.S s} (w : Written v k) (live : v.2.kind.live)
    (low : 0 < (Control.actor v).age.val) (high : (Control.actor v).age.val ≤ s.compute) : Ready v k :=
  ⟨live,w.fit,w.inner,w.wish,low,high,.inl w.deep,w.gives⟩

/-- **The wish of the end cell** in the work ages. -/
theorem end_wish (mem : (front i).center.kind = .member) (at' : (front i).center.addr.val = endAddr s k)
    (bond : paired (basis (front i)) (!k)) (lo : 0 < (front i).center.age.val) (hi : (front i).center.age.val ≤ s.compute)
    (gap : s.compute ≤ growAt s) : wishStep i k = .channel k := by
  have q := (stages s).1
  have silent : ¬announces i k := by
    rintro ⟨want,_⟩
    have own : legitimate (cells i).center k := .inl ⟨mem,index_end (x := (front i).center.toHead) at'⟩
    exact want.1.2.2 own
  have plain : ¬germWants i.center.2.sprout k := fun g => by
    have : i.center.2.sprout.kind = .member := mem
    rw [g.1] at this
    cases this
  have young : ¬growingTo i k := fun g => by have := g.1; omega
  have ext : extending i k := by
    refine ⟨by rw [mem]; exact fun h => Kind.noConfusion h,⟨lo,hi⟩,end_supported at' bond,.inr ⟨at',mem⟩,fun _ h => ?_⟩
    unfold channelLimit at h
    rw [at'] at h
    cases k <;> simp only [endAddr,ite_true,Bool.false_eq_true,ite_false] at h <;> omega
  rw [wishStep,ite_eq_right silent,ite_eq_right plain,ite_eq_right young,ite_eq_left ext]

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- **The root call.** -/
theorem root_call (b : Bool) (a : Follows i d) (m : i.center.2.kind = .member) (links : bound i)
    (at' : (front i).center.addr.val = endAddr s k)
    (lo : 0 < (front i).center.age.val) (hi : (front i).center.age.val ≤ s.compute) (gap : s.compute ≤ growAt s)
    (calm : (i.side (!k)).2.death.dying = false) : d.kind = .member ∧ Written (b,d) k := by
  have l : i.center.2.kind.live := by rw [m]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
  have young : i.center.2.core.val.age.val ≠ s.U-1 := fun c => by
    have h' : i.center.2.core.val.age.val ≤ s.compute := hi
    have e : growAt s ≤ stopAt s := Nat.sub_le _ _
    have a := stop_le s
    have b := (stages s).2.2.2.2.2
    omega
  obtain ⟨x,e⟩ := bound_writes a m links
  rw [ite_eq_right (fun h : ending i => young h.1)] at e
  subst e
  have ne : ¬endCell (!k) (cells i).center.toHead := fun h => far_end s k ((index_end (x := (front i).center.toHead) at').symm.trans h)
  have pair : paired (cells i) (!k) := ((links (!k)).resolve_left ne).1
  have on : (i.side (!k)).2.kind ≠ .vac := pair.2.2.1.1
  have w := end_wish (i := i) m at' pair lo hi gap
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

/-- **An end cell which writes a channel wish has read an age of the work part.** -/
theorem wish_age (b : Bool) (a : Follows i d) (l : i.center.2.kind.live) (w : (Control.actor (b,d)).wish k = .channel k) :
    0 < (front i).center.age.val ∧ (front i).center.age.val ≤ s.compute := by
  obtain ⟨x,rfl⟩ := a.on (a.remains l)
  change (put (assembled i (change i)) x).repair.wish k = _ at w
  rw [put_repair] at w
  change (if _ then Kind.latent else wishStep i k) = _ at w
  split at w
  · exact Kind.noConfusion w
  unfold wishStep at w
  split at w
  · exact Kind.noConfusion w
  split at w
  · exact Kind.noConfusion w
  split at w
  · exact Kind.noConfusion w
  split at w
  · rename_i e
    exact e.2.1
  · exact Kind.noConfusion w

#print axioms root_call
#print axioms calm_call
#print axioms wish_age

end
end Gacs.Paper.SteadyBirth.Chan
