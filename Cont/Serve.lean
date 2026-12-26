module

public import Cont.Clock

/-! What a ready growth sender does at the cell it addresses: `Served` follows from the sender's own fields and a weak blocker. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control Gap15
open Ten (Input Rob)
open scoped Classical ENNReal
noncomputable section
variable {s : Level} {i : Input (Control.S s)} {k : Bool}

/-- A growth sender toward k. -/
structure Ready (v : Control.S s) (k : Bool) : Prop where
  live : v.2.kind.live
  fit : (Control.actor v).dying.self = false
  inner : (Control.actor v).dying.side (!k) = false
  wish : (Control.actor v).wish k = .growth k
  low : growAt s < (Control.actor v).age.val
  high : (Control.actor v).age.val ≤ stopAt s
  grows : (Control.actor v).growing k = true
  deep : 1 < ((Control.actor v).depth (!k)).val ∨ firstOuter (Control.actor v) k
  gives : (Control.actor v).creating k = true

theorem weak_growth {c : Kind} (w : mild k c) (j : Bool) : stronger j (.growth k) c := .inl w

theorem Ready.asks (r : Ready (i.side (!k)) k) (on : i.center.2.kind ≠ .vac) (w : mild k i.center.2.kind) (no : yields k i.center.2)
    (far : (i.side k).2.kind = .vac ∨ mild k ((Control.actor (i.side k)).wish (!k))) : extRequest i (!k) true := by
  have e : Fourteen.intended (front i) (!k) = Kind.growth k := by
    unfold Fourteen.intended; rw [Bool.not_not]; exact r.wish
  refine ⟨on,?_,⟨?_,?_,r.inner,?_⟩,?_,⟨r.fit,?_⟩,?_⟩
  · unfold timed
    rw [ite_eq_left rfl,Bool.not_not]
    exact ⟨r.low,r.high,r.grows⟩
  · rw [e]; exact weak_growth w _
  · rw [Bool.not_not]; exact r.deep
  · rw [e,Bool.not_not]
    refine far.imp id fun f => weak_growth ?_ _
    exact f
  · rw [Bool.not_not]; exact r.wish
  · unfold Fourteen.issue; rw [Bool.not_not]; exact r.gives
  · intro at'
    have at₂ : (i.center.2.kind = Fourteen.ext true (!!k) ∧ paired (cells i) (!k)) ∨ shielded i.center.2 := by
      exact at'
    rcases at₂ with ⟨h,_⟩|h
    · rw [Bool.not_not] at h
      rw [h] at w
      exact lt_irrefl _ (show (Kind.growth k).strength < (Kind.growth k).strength from w)
    · exact no w h

theorem asked_only (p : Pure i) (r : Ready (i.side (!k)) k) (a : extRequest i (!k) true) :
    (∀ j, claimed i j → j = !k) ∧ ∀ j, ¬Seventeen.offer (Control.read i) j := by
  have two : ∀ j, (i.side j).2.kind.live → armLess (front i) j → j = !k := by
    intro j l q
    by_contra ne
    have e : j = k := by cases j <;> cases k <;> simp_all
    subst e
    have m := a.2.2.1
    cases j
    · exact unique_arm (front i) l.1 r.live.1 ⟨q,m⟩
    · exact unique_arm (front i) r.live.1 l.1 ⟨m,q⟩
  refine ⟨fun j c => two j (claim_live p c) (c.2.elim fun _ q => q.2.2.1),fun j o => ?_⟩
  have m : (i.side j).2.kind = .member := o.1.1
  have l : (i.side j).2.kind.live := by rw [m]; exact ⟨by decide,by decide⟩
  have q : armLess (front i) j := o.2.2.1.arm
  have e := two j l q
  subst e
  have w : (Control.actor (i.side (!k))).wish (!!k) = .member := o.2.1
  rw [Bool.not_not,r.wish] at w
  exact Kind.noConfusion w

/-- **A blocker off the grid of a ready sender is served.** -/
theorem Ready.serves (p : Pure i) (r : Ready (i.side (!k)) k) (q : settled ((i.side (!k)).2.req k)) (off : i.adjacent (!k) = false)
    (on : i.center.2.kind ≠ .vac) (w : mild k i.center.2.kind) (no : yields k i.center.2)
    (far : (i.side k).2.kind = .vac ∨ mild k ((Control.actor (i.side k)).wish (!k))) : Served i (!k) := by
  have a := r.asks on w no far
  have o := asked_only p r a
  refine ⟨a,o.1,o.2,off,!k,off,r.live,r.fit,by rw [Bool.not_not]; exact q,.inr ?_⟩
  have h : (i.side (!k)).2.core.val.age.val ≤ stopAt s := r.high
  refine h.trans ?_
  unfold stopAt
  have : 2 ≤ shrinkAges := by decide
  have := Nat.mul_le_mul_right s.Q this
  omega

end
end Gacs.Paper.SteadyBirth
