module

public import Gacs.Paper.Control.Consumers
public import Gacs.Paper.Frontier.Service
public import Gacs.Paper.S17.Brace

/-! 17.2 for the actual layers in Frontier.Handover. The first-loss clock
and the unexposed parent protection come from Control.step on each layer.
No assumption on the histories of the parent and child is made here. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Control
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {i : Ten.Input (S s)} {z : D s}

/-- 14.6–10 never pay an extension request by killing a Member.
Every offered extension has strictly lower priority. -/
theorem member_priority (h : i.center.2.kind = .member) :
    ¬extPressure i := by
  rintro ⟨_,j,g,q⟩
  have k := q.1.2.2.1.1
  change stronger j (((front i).side j).wish (!j)) i.center.2.kind at k
  rw [q.1.2.2.2.1,h] at k
  cases j <;> cases g <;> unfold stronger at k <;>
    exact (by revert k; decide)

/-- On this input none of the concurrent 14.2 death callers has its guard. -/
theorem no_call (m : i.center.2.kind = .member) (b : braced (cells i)) :
    ¬Control.charged i := by
  have e (j : Bool) : supportsAt (cells i) j ∨ covered (cells i).center j :=
    (b j).imp_right (fun x => Or.inl ⟨m,x⟩)
  rintro (h|⟨j,h⟩|⟨j,h,k,_⟩|⟨_,j,_,n,k⟩|h|⟨⟨j,h⟩,_⟩|timeout)
  · exact h.1 m
  · have z : i.center.2.kind = .germ := h.1.1
    exact Kind.noConfusion (m.symm.trans z)
  · exact purge_member i m k ((e j).resolve_left h)
  · exact k ((e j).resolve_left (fun t => n t.1))
  · exact member_priority m h
  · exact Kind.noConfusion (m.symm.trans h)
  exact (timeout.1.2.1 m).elim

/-- Even at a cut a protected nonterminal Member remains a Member and
cancels any previous death announcement on the same switch. -/
theorem sheltered (a : Follows i z) (m : i.center.2.kind = .member)
    (k : ¬Gap15.terminal (actor i.center)) (b : braced (cells i)) :
    z.kind = .member ∧ z.death.dying = false := by
  have timer : timerOut i = some (fresh p₁) := ite_eq_right (no_call m b)
  have l : i.center.2.kind.live := by simp [m,Kind.live]
  have state : z.kind = .member := by
    rw [a.kind,change,ite_eq_right l.1,ite_eq_right l.2,living,timer]
    dsimp only
    by_cases h : ending i
    · rw [ite_eq_left h,finish,ite_eq_right (show ¬Control.terminal i from fun y => k ⟨h.1,y⟩)]
      rfl
    rw [ite_eq_right h]
    exact m
  have v := (a.survivor l (by simp [state,Kind.live])).1
  rw [timer] at v
  rw [← Option.some.inj v]
  exact ⟨state,rfl⟩

/-- Every successful activation starts with the death bit down, even
if the passive letter had been set to die. -/
theorem starts_clear (a : Follows i z) (h : i.center.2.kind = .latent)
    (m : z.kind = .member) : z.death.dying = false := by
  obtain ⟨j,q,_,_,g⟩ := (change_latent i a.clean h).member_read h (a.kind.symm.trans m)
  obtain ⟨x,rfl⟩ := a.on (by simp [m])
  rw [put_death,g]
  rfl

/-- A new member starts with the full two-phase death count. -/
theorem starts_fresh (a : Follows i z) (h : i.center.2.kind = .latent)
    (m : z.kind = .member) : z.death = fresh p₁ := by
  obtain ⟨j,q,_,_,g⟩ := (change_latent i a.clean h).member_read h (a.kind.symm.trans m)
  obtain ⟨x,rfl⟩ := a.on (by simp [m])
  rw [put_death,g]
  rfl

/-- Each live write spends at most one unit of the death count. -/
theorem spends_one (f : Follows i z) (y : i.center.2.kind.live) (l : z.kind.live) :
    Fourteen.left i.center.2.death ≤ Fourteen.left z.death + 1 := by
  have step := (f.survivor y l).1
  rw [timerOut] at step
  split at step
  · exact (Fourteen.drops _ (by decide : 0 < p₁) step).le
  rw [← Option.some.inj step]
  exact (Fourteen.range _ (by decide : 0 < p₁)).2

variable {p : Frontier.Design} {d : ℝ} (j : Frontier.Stage p d)

/-- Each actual level has the required timer and survival properties. -/
theorem actualLives : LifeRules j.A j.mortality where
  timed := by
    refine ⟨fun _ => show 4 ≤ p₁ from by decide,?_⟩
    intro u z f l m _ _
    obtain ⟨_,_,a⟩ := j.side f
    left
    unfold Fourteen.status
    rw [ite_eq_left m]
    exact a.served l m
  born := by
    intro i z q
    obtain ⟨_,_,a⟩ := j.side (x:=i.center) (y:=z) ⟨_,rfl,q⟩
    exact starts_clear a
  reset := by
    intro w y v h m l b
    have timer := ((j.physical w y v h).survivor
      (by change (j.A.F (w y)).kind.live; rw [m]; trivial)
      (by change (j.A.F v).kind.live; rw [l]; trivial)).1
    rw [timerOut,ite_eq_right (no_call (i:=j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B w y))) m b)] at timer
    exact congrArg Timer.dying (Option.some.inj timer).symm
  stays w y v h := sheltered (j.physical w y v h)
  fuse := by
    refine ⟨fun v => Fourteen.left (j.cell v).2.death,?_,?_,?_⟩
    · intro i z q l m
      obtain ⟨_,_,a⟩ := j.side (x:=i.center) (y:=z) ⟨_,rfl,q⟩
      have full : (j.cell z).2.death = fresh p₁ := starts_fresh a l m
      change 200 ≤ Fourteen.left (j.cell z).2.death
      rw [full]
      decide
    · intro v w q l m
      obtain ⟨_,_,a⟩ := j.side q
      exact spends_one a l m
    · intro v on
      change (j.cell v).2.death.dying = true at on
      have := (j.cell v).2.death.wait.isLt
      simp only [Fourteen.left,on,ite_true,p₁,p₀] at this ⊢
      split_ifs <;> omega

/-- The two-phase reading clock is the one actually stored in the control letter. -/
def actualPurge : Purging j.A where
  phase v := (j.cell v).2.death.wait
  call w x z h := (j.physical w x z h).purging

/-- Even at the lowest layer, actual physical reads pay the priority death countdown. -/
theorem actualFast : priorityKill j.fields (actualPurge j) := by
  rintro _ z q ⟨w,y,rfl⟩ k v u m
  exact raw_priority (j.raw (z:=z) (i:=Ten.neighborhood j.M.L j.M.B w y)
    (j.physical w y z q)) k m u v

/-- All ports used by the Purge scan on the physical tape obey the same
depth, dying report and rear-priority rules as the active controller. -/
theorem actualStrict : Strict j.fields where
  watch w x z h l b := (j.physical w x z h).watch l b
  write i z b h m w := by
    obtain ⟨k,c,y,a,_,o⟩ := j.normalize i z h
    have active := (priority _ _).mp (o.ordered m b w)
    apply (priority _ _).mpr
    refine ⟨Frontier.Stage.wish j.M.L j.fields.repair c y a active.1,?_⟩
    change delta < ((j.cell i.center).2.depth (!b)).val
    rw [← c]
    exact active.2

end
end Gacs.Paper.Seventeen
