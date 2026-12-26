module

public import Gacs.Paper.Frontier.DuetGermLife

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}
open Fifteen Seventeen
namespace Ridge
variable {x X O Y : ℤ} {D : Bool} {p q : Time}

variable {τ : ℕ → Time}

namespace Sprout
open Time19.Chase
variable {n : ℕ}

/-- A low germ at a poll coordinate started a new life after w.
The selected activation is retained through the observation. -/
theorem last (c : Seventeen.Locus.Column j.A x a t)
    (seen : ∀ q ∈ Set.Icc a t, viewed j.A x q)
    (early : a+j.s.high < w) (time : v ∈ Set.Icc w t)
    (span : t ≤ a+reachSpan j.s)
    (first : Warm (g:=g) j x w) (young : Growing (g:=g) j x v n) :
    ∃ u b, w < u ∧ u < b ∧ b ≤ v ∧ b < u+j.s.high ∧
      producedAt j.A x u b ∧ holdsUntil j.A x u b ∧ (j.data x u).kind = .latent ∧
      ∀ r ∈ Set.Icc b v, (j.data x r).kind.live := by
  have bad := broken c seen early time span first young
  unfold Seventeen.Locus.Column.unbroken at bad
  push Not at bad
  obtain ⟨r,day,sw,dead⟩ := bad
  have now : (j.data x v).kind.live := by rw [young.1];trivial
  obtain ⟨i,b,began,atI,follow,before,miss,on⟩ := Gap15.enters j.ground.regular.right
    j.ground.regular.finite (fun y => (j.A.F y).kind.live) sw day.2 dead now
  have br : a < b := day.1.trans_le (began.trans follow.1.le)
  have check := c.check _ ⟨br,before.trans time.2⟩ follow.2.1
  have live := on b ⟨le_rfl,before⟩
  have old : j.M.L.present (j.h x i) := by
    rcases prior_live j.A c.ground check.1 live with ⟨z,_⟩|⟨_,e,pres⟩
    · exact ((zero_le.trans_lt br).ne' z).elim
    have left : leftValue j.h x b (j.h x i) :=
      ⟨i,follow.1,fun _ l k => throughout j.ground.regular.right follow l.le k⟩
    rwa [left_unique left e]
  obtain ⟨u,iu,lag,top,eq,act⟩ :=
    Fourteen.observation j.ground.tests j.ground.regular.right j.ground.regular.finite
      atI follow old check.2
  have ub := (lt_add_of_pos_right u (quarter_pos j.s)).trans_le lag
  have held : holdsUntil j.A x u b := fun _ l =>
    (throughout j.ground.regular.right follow (iu.le.trans l.1) l.2).trans eq.symm
  have inert : ¬(atCell j.A ⟨x,u⟩).kind.live := by
    change ¬(j.A.F (j.A.h x u)).kind.live
    rw [eq]
    exact miss
  have lat : (j.data x u).kind = .latent := (j.table (funds j)).latent act inert live
  refine ⟨u,b,?_,ub,before,top,act,held,lat,on⟩
  by_contra! fail
  rcases lt_or_ge w b with l|l
  · have e : (j.data x w).kind = .latent := by
      unfold Stage.data
      rw [show j.h x w = j.h x u from held w ⟨fail,l⟩]
      exact lat
    exact first.elim (fun z => Kind.noConfusion (z.symm.trans e)) (fun z => z.1.2 e)
  have run (q) (z : q ∈ Set.Icc w v) := on q ⟨l.trans z.1,z.2⟩
  obtain ⟨path⟩ := c.lifetime (z':=⟨x,v⟩) time.1 run early time.2
    (seen w ⟨le_self_add.trans early.le,time.1.trans time.2⟩) span
  have high := first.resolve_left (run w ⟨le_rfl,time.1⟩).1
  have off : (j.data x v).kind ≠ .member := by rw [young.1];decide
  have later := (Cradle.Splice.meter j (funds j) path off).1
  rcases high.2 with localMember|large
  · exact Kind.noConfusion (localMember.symm.trans (raw path young.1).1)
  exact young.2.2.not_ge ((large.trans later).trans (Nat.le_add_right _ _))

end Sprout

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

