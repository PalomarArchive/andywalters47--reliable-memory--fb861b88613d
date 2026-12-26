module

public import Gacs.Paper.Control.FirstRead
public import Cont.Germmute

/-! §21.3. One call of the rule, for long waits. The death timer of a letter which is not marked to retire pays for
131 further calls, and a fresh one for 263. A newborn copies an age only from a germ which wishes a germ, and such a germ
is not above `stopAt`. The creation timer of a newborn is not up before 16 calls. -/

@[expose] public section

namespace Gacs.Paper.Control
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level} {i : Input (S s)} {d : D s} {n : ℕ}

theorem able.reserve_long {j : Bool} (b : able d j) : Control.reserve d 130 := by
  obtain ⟨h,g,_,u⟩ := b
  have q := stages s
  have big : 4*s.Q ≤ s.U := by unfold Level.U; omega
  refine ⟨h,?_,u.imp_right (fun r => by omega)⟩
  simp only [Fourteen.left,g,Bool.false_eq_true,ite_false,p₁,p₀]
  omega

theorem Follows.long_timer (a : Follows i d) (e : reserve i.center.2 (n+1)) (l : n < 260) :
    n < Fourteen.left d.death := by
  have h := (a.survivor e.1 (a.covered_live e)).1
  unfold timerOut at h
  split at h
  · have p := Fourteen.drops _ (by decide : 0 < p₁) h
    have k := e.2.1
    omega
  have r := (Option.some.inj h).symm
  rw [r]
  exact l.trans_le (by decide)

/-- `Follows.spend` for up to 260 calls. -/
theorem Follows.spend_long (a : Follows i d) (e : reserve i.center.2 (n+1)) (l : n < 260)
    (m : i.center.2.kind = .member → ¬Seventeen.moves (pulseRead i) i.center.2.depth) :
    reserve d n ∧ d.kind = i.center.2.kind := by
  have z : reserve i.center.2 (0+1) := e.weaken (by omega)
  have kind := (a.spend z (by decide) m).2
  have live := a.covered_live e
  have y : d.core.val.toHead = (change i).core.val.toHead := a.head live.1
  have ages := congrArg Head.age y
  have doom := congrArg Head.doomed y
  have size := stages s
  have big : s.stop+4*s.Q = s.U := rfl
  refine ⟨⟨live,a.long_timer e l,?_⟩,kind⟩
  rcases (a.survivor e.1 live).2 with ⟨_,h⟩|⟨_,_,h⟩
  · rw [h] at ages doom
    change d.core.val.age = ageOut i at ages
    change d.core.val.doomed = if decision i then i.center.2.result.doomed else headDoom i at doom
    rw [ages]
    have inc := age_limit m
    by_cases v : decision i
    · have eq : i.center.2.core.val.age.val = s.process := v.1
      right; omega
    by_cases active : doomPhase s (cells i).center.age.val
    · have enough : i.center.2.core.val.age.val+7*s.Q ≤ s.U := active.2.2
      have sz := size.1
      right; omega
    rcases e.2.2 with ⟨g,b⟩|b
    · left
      rw [a.kind,h,doom,ite_eq_right v]
      exact ⟨g,headDoom_false i ((retained i active).trans b)⟩
    right; omega
  rw [h] at ages
  change d.core.val.age = zeroAge s at ages
  right
  rw [ages]
  change 0+n < s.U
  omega

theorem Follows.keeps_long (a : Follows i d) (g : i.center.2.kind = .germ) (h : reserve i.center.2 (n+1)) (k : n < 260) :
    reserve d n ∧ d.kind = .germ := by
  obtain ⟨u,v⟩ := a.spend_long h k (fun v => by rw [v] at g; contradiction)
  exact ⟨u,v.trans g⟩

/-- A newborn copies an age only from a germ with a wish for it. -/
theorem wake_age {e : Edit s} (w : Wake i e) (h : i.center.2.kind = .latent) (g : e.kind = .germ)
    (src : ∀ j, i.adjacent j = true → (i.side j).2.kind = .germ → (Control.actor (i.side j)).wish (!j) = .germ →
      (i.side j).2.core.val.age.val + 230 < s.U) :
    e.death = fresh p₁ ∧ e.core.val.age.val + 230 < s.U := by
  cases w with
  | start =>
    refine ⟨rfl,?_⟩
    change 0+230 < s.U
    have := (stages s).1
    unfold Level.U
    omega
  | hold => exact False.elim (Kind.noConfusion (h.symm.trans g))
  | gone => exact False.elim (Kind.noConfusion (show Kind.vac = .germ from g))
  | member => exact False.elim (Kind.noConfusion (show Kind.member = .germ from g))
  | expand j k _ _ v a _ c =>
    have kg : k = .germ := g
    rcases v with ⟨_,o⟩|⟨l,q,_⟩
    · exact ⟨rfl,src j a o.1 o.2.1⟩
    · rw [kg] at q
      cases l <;> exact Kind.noConfusion q

/-- The first call of a newborn. -/
theorem Follows.begins_long (a : Follows i d) (h : firstRead i.center.2)
    (src : ∀ j, i.adjacent j = true → (i.side j).2.kind = .germ → (Control.actor (i.side j)).wish (!j) = .germ →
      (i.side j).2.core.val.age.val + 230 < s.U) :
    reserve d 230 ∧ d.kind = .germ := by
  have g : d.kind = .germ := a.kind.trans (instant h)
  have l : d.kind.live := by simp [g,Kind.live]
  obtain ⟨t,b⟩ := wake_age (change_latent _ a.clean h.1) h.1 (instant h) src
  have p : d.core.val.toHead = (change i).core.val.toHead := a.head l.1
  have eq : d.death = (change i).death := by
    obtain ⟨x,rfl⟩ := a.on l.1
    rw [put_death]
    rfl
  refine ⟨⟨l,?_,Or.inr ?_⟩,g⟩
  · rw [eq,t]; decide
  rw [show d.core.val.age = (change i).core.val.age from congrArg Head.age p]
  exact b

/-- One call pays at most one unit of the short wait before a creation. -/
theorem Follows.quick_pays (a : Follows i d) (l : i.center.2.kind ≠ .vac) (p : d.kind ≠ .vac) (j : Bool) :
    quick (i.center.2.req j) ≤ quick (d.req j)+1 := by
  rw [a.request l p j]
  exact (guarded_bounds _ _ _ _).2.1

theorem quick_unloaded : quick unloaded = 16 := by decide

theorem quick_settled {q : Request} (h : settled q) : quick q = 0 := by simp [quick,h.1]

end
end Gacs.Paper.Control
