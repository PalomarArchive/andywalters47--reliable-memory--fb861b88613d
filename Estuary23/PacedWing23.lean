module

public import Estuary23.FirstSilence23

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.WingLine
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal Control
noncomputable section
set_option maxRecDepth 3000
set_option maxHeartbeats 700000
variable {p : Design} {e : ℝ} {j : Stage p e}
  {x y : ℤ} {a b t w v z u : Time} {d : Bool} {s : Level}

open Control in
private theorem dueOfGrowth {i : Ten.Input (S s)} {c : D s}
    (act : Follows i c) (lat : i.center.2.kind = .latent)
    (growth : c.kind = .growth d) : dueExt i (!d) true := by
  have ext {E : Edit s} (w : Wake i E) (k : E.kind = .growth d) : dueExt i (!d) true := by
    cases w with
    | start => exact False.elim (Kind.noConfusion (show Kind.germ = .growth d from k))
    | gone => exact False.elim (Kind.noConfusion (show Kind.vac = .growth d from k))
    | hold => exact False.elim (Kind.noConfusion (lat.symm.trans k))
    | member => exact False.elim (Kind.noConfusion (show Kind.member = .growth d from k))
    | expand r h _ _ v _ _ _ =>
      change h = .growth d at k
      subst h
      rcases v with ⟨z,_⟩|⟨g,z,due⟩
      · contradiction
      cases g
      · exact False.elim (Kind.noConfusion (show Kind.growth d = .channel (!r) from z))
      have eq := Kind.growth.inj (show Kind.growth d = .growth (!r) from z)
      rw [eq,Bool.not_not];exact due
  exact ext (change_latent i act.clean lat) (act.kind.symm.trans growth)

/-- Inward tracing through the real controller. Even credit from a
foreign prior occupant is unusable on a new arm of the same direction. -/
theorem paced (q : Quiet j.s j.L j.h x a b)
    (ready : 2*j.s.high ≤ a) (loc : y = Ten.shift x (!d) j.M.B)
    (len : a+j.s.low = w) (last : v+j.s.low ≤ b)
    (st : switch j.h y z) (nt : Seven.nextSwitch j.h y z w)
    (lat : (j.data y z).kind = .latent) (live : (j.data y w).kind.live)
    (atX : switch j.h x t) (before : Seven.nextSwitch j.h x t v)
    (sleep : (j.data x t).kind = .latent) (grown : (j.data x v).kind = .growth d)
    (act : Control.Follows (j.inputAt x u) (j.data x v)) (eq : j.h x u = j.h x t)
    (wu : w ≤ u) (lag : u+j.s.low/4 ≤ v) :
    w+1000000*j.s.low ≤ v := by
  have mid : u ≤ v := le_self_add.trans lag
  have quiet := firstSilence q ready loc len ((add_le_add_left (wu.trans mid) _).trans last)
    st nt lat live
  have asleep : (j.inputAt x u).center.2.kind = .latent := by
    change (j.cell (j.h x u)).2.kind = .latent
    rw [eq]; exact sleep
  obtain ⟨req,paid⟩ := dueOfGrowth act asleep grown
  have delay : a+2*j.s.low ≤ u := le_of_not_gt fun h =>
    quiet u ⟨(le_self_add.trans_eq len).trans wu,h⟩ req
  change ((j.cell (j.h x u)).2.growWait (!d) true).val = 1 at paid
  rw [eq] at paid
  change ((j.data x t).growWait (!d) true).val = 1 at paid
  have on : j.present x t := (p.present j.n _).mpr (sleep.trans_ne (by decide))
  have early : a < v := (lt_add_of_pos_right _ (by have := (limits j.s).2.2.1; positivity :
      0 < 2*j.s.low)).trans_le (delay.trans mid)
  have gg := (j.quiet_test q ready (x:=x) (by simp)
    (early.trans_le le_self_add) (le_self_add.trans last)).2
  have upper₀ : v ≤ t+j.s.high :=
    Fourteen.upper j.ground.tests before on (arm_self _ gg) j.ground.regular.right
  have rate : 402*j.s.high ≤ 403*j.s.low := by
    unfold Level.high Level.low
    exact_mod_cast j.s.plan.lock_cost j.s.n
  have pos := (limits j.s).2.2.1
  have past : a+j.s.high < t := by
    rify at lag pos rate upper₀ delay ⊢
    linarith only [lag,pos,rate,upper₀,delay]
  have r := agedIssuer q ready quiet atX on past (before.1.le.trans (le_self_add.trans last))
  rw [paid,Nat.cast_one,one_mul] at r
  have price : 1000002 ≤ (Gap15.growDelay:Time) := by
    exact_mod_cast (by decide : (1000002:ℕ) ≤ Gap15.growDelay)
  have cost := mul_le_mul_of_nonneg_right price pos.le
  have vt := before.1
  rify at r len vt cost ⊢
  linarith only [r,len,vt,cost]
end
end Gacs.Paper.Frontier.Stage.WingLine
