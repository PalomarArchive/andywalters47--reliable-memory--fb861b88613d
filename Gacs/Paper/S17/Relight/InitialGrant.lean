module

public import Gacs.Paper.S17.Relight.GrantRecover

/-! §17.2. The initial data of a service attempt consist of a real
grant, two dwell observations of each other bond, the supplied
post-grant discharge history and two residual mark counters. No
promise about the remainder of the 3026H service interval. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open Eleven Twelve Thirteen Fourteen Fifteen Nineteen Seventeen Gap15
open scoped Classical ENNReal
noncomputable section
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
namespace Chain

variable {p : Design} {η : ℝ} {j : Stage p η} {x y : ℤ} {k i n : ℕ}
  {a b u t v : Time}

/-- Adjacent held lifetimes concatenate without an extra dwell. -/
theorem attach_run (l : MemberRun j.A x u a) (r : MemberRun j.A x a t) :
    MemberRun j.A x u t := by
  refine ⟨j.ground,l.first.trans r.first,?_,?_⟩
  · intro z h
    rcases le_total z a with m|m
    · exact l.live _ ⟨h.1,m⟩
    exact r.live _ ⟨m,h.2⟩
  intro z h
  rcases le_total z a with m|m
  · exact l.tests _ ⟨h.1,m⟩
  exact r.tests _ ⟨m,h.2⟩

theorem laterGrant.along (g : laterGrant j x y a a)
    (l : MemberRun j.A x a t) (r : MemberRun j.A y a t) :
    laterGrant j x y a t := by
  obtain ⟨u,z,h,m,p,q,w,f⟩ := g
  exact ⟨u,z,h,m,attach_run p l,attach_run q r,w,f⟩

theorem contactOrder.along (g : contactOrder j x k a a)
    (l : MemberRun j.A (Nineteen.place j.s x k) a t)
    (r : MemberRun j.A (Nineteen.place j.s x (k+1)) a t) :
    contactOrder j x k a t := g.imp (fun p => p.along l r) (fun p => p.along r l)

/-- The bound is used on two actual lips only and starts one
upper period in, so no subsequently charged read predates the grant.
A Decay already acquired from a higher neighbor is explicitly excluded. -/
def reserveAt (j : Stage p η) (y : ℤ) (u : Time) :=
  loadAt j.fields ⟨y,u⟩ < healSpan ∧
    j.flagged y (u+j.s.high) = false ∧ 150004 ≤ j.markLeft y (u+j.s.high)

/-- Early age window, sufficient for the first-half recovery case.
Includes zero; a negative correction through zero has to be ruled
out by the actual signed-height tests, not by assumption. -/
def frontRow (j : Stage p η) (x : ℤ) (c : Config ℤ j.L.S) :=
  ∀ n < j.s.Q, let y := j.A.F (c (Nineteen.place j.s x n))
    y.kind = .member ∧ 2*y.age.val < j.s.U

structure Seed (j : Stage p η) (x : ℤ) (k : ℕ) (a : Time) : Prop where
  left : 45 ≤ k
  right : k+46 < j.s.Q
  addr : ∀ n < j.s.Q, (plate j x a n).addr.val = n
  hue : (plate j x a k).color = (plate j x a (k+1)).color
  age : ∀ n < j.s.Q, 2*((plate j x a n).age.val+150003) < j.s.U
  ready : ∀ w ∈ Set.Icc a (a+43*j.s.high), frontRow j x (atTime j.h w)
  warm : ∀ w ∈ Set.Ico a (a+2*j.s.high), ∀ n, n+1 < j.s.Q → n ≠ k → joint j.A x w n
  grant : contactOrder j x k a a
  reserve : ∀ m, (m = k ∨ m = k+1) →
    reserveAt j (Nineteen.place j.s x m) a
  close : let c := plate j x a
    (c k).age.val ≤ (c (k+1)).age.val + 96 ∧
    (c (k+1)).age.val ≤ (c k).age.val + 96

/-- Build the whole measured band from a tested *prefix*. The
end of this prefix can precede the first disputed observation. -/
theorem Seed.band (g : Seed j x k a)
    (safe : j.pitchGuard x a t)
    (l : a ≤ t) (h : t ≤ a+100000*j.s.high)
    (rows : ∀ w ∈ Set.Icc a t, frontRow j x (atTime j.h w)) :
    Band j x k a t := by
  have owns (m) (on : m < j.s.Q) : MemberRun j.A (Nineteen.place j.s x m) a t :=
    ⟨j.ground,l,fun w d => (rows w d m on).1,safe _ on⟩
  have space := g.right
  refine ⟨g.left,g.right,h,owns,g.addr,g.hue,?_,
    fun w d r => g.warm w ⟨d.1,r⟩,
    g.grant.along (owns _ (by omega)) (owns _ (by omega)),g.close⟩
  intro w d n on
  have early : 2*(plate j x w n).age.val < j.s.U := (rows w d n on).2
  have charge := g.age n on
  omega

end Chain
end
end Gacs.Paper.Frontier.Stage
