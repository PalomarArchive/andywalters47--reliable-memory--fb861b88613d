module

public import Gacs.Paper.Control.Reserve

/-! G → §21.3. Fresh aligned landings activate at the first update. The copied germ age is charged against the old source, including the unaligned or malformed proposal branches. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level} {i : Input (S s)} {d : D s} {n m : ℕ}

/-- The part of a fresh birth that prevents it from lingering as
a hidden remnant or activating as an old extension. -/
def firstRead (x : D s) :=
  x.kind = .latent ∧ x.death.dying = false ∧
    ∀ j g, (x.growWait j g).val ≠ 1

/-- Even a corrupted vacant letter cannot supply a preloaded
extension order because the old vacancy cancels the timer. -/
theorem Follows.canonical (a : Follows i d) (l : i.center.2.kind = .vac)
    (p : d.kind ≠ .vac) : firstRead d := by
  obtain ⟨c,y,_⟩ := a.fresh l p
  refine ⟨c,by rw [y]; rfl,?_⟩
  have k : (change i).kind = .latent := a.kind.symm.trans c
  obtain ⟨x,rfl⟩ := a.on p
  intro j g
  have no : ¬extRequest i j g := fun q => q.1 l
  have no' : ¬(dueExt i j g ∧ i.center.2.kind.live) := fun q => no q.1.1
  have clear : growTick i j g = loaded _ := by
    rw [growTick,ite_eq_right no',decide_eq_false no,cancel]
  have eq : (put (assembled i (change i)) x).growWait = growTick i := by
    unfold put
    split <;> change (if _ then _ else _) = _
    all_goals exact ite_eq_left (Or.inl k)
  rw [eq,clear]
  exact (by decide : (loaded Gap15.growDelay).val ≠ 1)

private theorem receive_kind (j : Bool) :
    (receive i j .germ (germStart i)).kind = .germ ∨
    (receive i j .germ (germStart i)).kind = .vac := by
  unfold receive
  split
  · split
    · dsimp only; split <;> exact Or.inl rfl
    exact Or.inl rfl
  exact Or.inr rfl

/-- The first read has no route through a due extension,
a pending passive wait or immediate disappearance. -/
theorem instant (h : firstRead i.center.2) : (change i).kind = .germ := by
  obtain ⟨l,d,w⟩ := h
  have no (j g : Bool) : ¬dueExt i j g := fun z => w j g z.2
  have y : (prefer i).kind = .germ ∨ (prefer i).kind = .vac := by
    unfold prefer
    split
    · rw [takeMember,ite_eq_left d]; exact Or.inl rfl
    split
    · rw [takeMember,ite_eq_left d]; exact Or.inl rfl
    simp only [other_fresh i d,plainOther,ite_eq_right (no _ _),d,Bool.false_eq_true,false_and,ite_false]
    split
    · exact receive_kind false
    split
    · exact receive_kind true
    exact Or.inl rfl
  have m : i.center.2.kind ≠ .vac := by simp [l]
  rw [change,ite_eq_right m,ite_eq_left l,dormant,ite_eq_left d]
  split
  · rfl
  exact y.resolve_right (by assumption)

/-- Incoming germ age can only be copied from a visible
adjacent germ. Every other start has age zero. -/
theorem initial_age {e : Edit s} (w : Wake i e)
    (h : i.center.2.kind = .latent) (g : e.kind = .germ)
    (src : ∀ j, i.adjacent j = true → (i.side j).2.kind = .germ →
      (i.side j).2.core.val.age.val + 48 < s.U) :
    e.death = fresh p₁ ∧ e.core.val.age.val + 48 < s.U := by
  cases w with
  | start =>
    refine ⟨rfl,?_⟩
    change 0+48 < s.U
    have := (stages s).1
    unfold Level.U
    omega
  | hold => exact False.elim (Kind.noConfusion (h.symm.trans g))
  | gone => exact False.elim (Kind.noConfusion (show Kind.vac = .germ from g))
  | member => exact False.elim (Kind.noConfusion (show Kind.member = .germ from g))
  | expand j k _ _ _ a _ c => exact ⟨rfl,src j a (c.2.2.1.mp g)⟩

/-- On its first true update the aligned child is visible
and has at least 48 calls before any possible live loss. -/
theorem Follows.begins (a : Follows i d) (h : firstRead i.center.2)
    (src : ∀ j, i.adjacent j = true → (i.side j).2.kind = .germ →
      (i.side j).2.core.val.age.val + 48 < s.U) :
    reserve d 48 ∧ d.kind = .germ := by
  have g : d.kind = .germ := a.kind.trans (instant h)
  have l : d.kind.live := by simp [g,Kind.live]
  obtain ⟨t,b⟩ := initial_age (change_latent _ a.clean h.1) h.1 (instant h) src
  have p : d.core.val.toHead = (change i).core.val.toHead := a.head l.1
  have eq : d.death = (change i).death := by
    obtain ⟨x,rfl⟩ := a.on l.1
    rw [put_death]
    rfl
  refine ⟨⟨l,?_,Or.inr ?_⟩,g⟩
  · rw [eq,t]; decide
  rw [show d.core.val.age = (change i).core.val.age from congrArg Head.age p]
  exact b

/-- No correction is permitted on the fresh germ itself. -/
theorem Follows.keeps_germ (a : Follows i d) (g : i.center.2.kind = .germ)
    (h : reserve i.center.2 (n+1)) (k : n < 48) :
    reserve d n ∧ d.kind = .germ := by
  obtain ⟨u,v⟩ := a.spend h (by omega) (fun v => by rw [v] at g; contradiction)
  exact ⟨u,v.trans g⟩

end
end Gacs.Paper.Control
