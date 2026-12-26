module

public import Gacs.Paper.Frontier.TraverseDebt

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace Traverse
open Control Stage
set_option maxHeartbeats 820000
variable {s : Level} {c : Ten.Input (S s)} {d : D s} {e : Edit s} {i : Bool}

theorem plainOrder (lat : (plainOther c).kind = .latent) :
    (∀ j g, ¬dueExt c j g) ∧ ∃ j g, extRequest c j g := by
  have avoid (j : Bool) (k : Kind) (l : k.live)
      (a : (receive c j k (germStart c)).kind = .latent) : False := by
    rcases receiveNow (c:=c) (i:=j) k l with f|f
    · exact Kind.noConfusion (f.symm.trans a)
    exact f.2 a
  unfold plainOther at lat
  split at lat
  · exact (avoid _ _ (by decide : (Kind.channel true).live) lat).elim
  split at lat
  · exact (avoid _ _ (by decide : (Kind.channel false).live) lat).elim
  split at lat
  · exact (avoid _ _ (by decide : (Kind.growth true).live) lat).elim
  split at lat
  · exact (avoid _ _ (by decide : (Kind.growth false).live) lat).elim
  split at lat
  · exact (avoid _ _ (by decide : Kind.germ.live) lat).elim
  split at lat
  · exact (avoid _ _ (by decide : Kind.germ.live) lat).elim
  split at lat
  · rename_i h
    exact ⟨fun j g => by cases j <;> cases g <;> assumption,h.2⟩
  exact False.elim (Kind.noConfusion (show Kind.germ = .latent from lat))

theorem yieldOrder {j : Bool} {e : Edit s} (lat : (growYield c j e).kind = .latent) :
    e.kind = .latent ∨ ∃ g, extRequest c j g ∧ ¬dueExt c j g := by
  unfold growYield at lat
  split at lat
  · rename_i claim
    split at lat
    · split at lat
      · exact .inl lat
      · rename_i early
        obtain ⟨g,ask⟩ := claim.2
        exact .inr ⟨g,ask,fun q => early ⟨g,q⟩⟩
    · exact False.elim (Kind.noConfusion (show Kind.vac = .latent from lat))
  · exact .inl lat

theorem activeOrder (lat : (other c).kind = .latent) :
    ∃ j g, extRequest c j g ∧ ¬dueExt c j g := by
  rcases yieldOrder lat with lat|⟨g,h⟩
  · rcases yieldOrder lat with lat|⟨g,h⟩
    · obtain ⟨no,j,g,ask⟩ := plainOrder lat
      exact ⟨j,g,ask,no j g⟩
    · exact ⟨true,g,h⟩
  · exact ⟨false,g,h⟩

theorem paidArm {g : Bool} (act : Follows c d) (l : c.center.2.kind = .latent)
    (h : d.kind = .latent) (ask : extRequest c i g) (no : ¬dueExt c i g) :
    debt d i (some g) < debt c.center.2 i (some g) := by
  have off : d.kind ≠ .vac := by simp [h]
  have k := act.kind.symm.trans h
  obtain ⟨x,rfl⟩ := act.on off
  have eq : (put (assembled c (change c)) x).growWait = growTick c := by
    unfold put
    split <;> change (if _ then _ else _) = _
    all_goals exact ite_eq_left (Or.inl k)
  have inactive : ¬(dueExt c i g ∧ c.center.2.kind.live) := fun h => h.2.2 l
  change remain ((put _ x).growWait i g) < remain (c.center.2.growWait i g)
  rw [eq,growTick,ite_eq_right inactive,decide_eq_true ask]
  exact less (by decide : 0 < Gap15.growDelay) _ fun e => no ⟨ask,e⟩

/-- Once the rear request is on, every actual latent write consumed
one unit from its selected counter, even on an unaligned face. -/
theorem invoice (act : Follows c d) (l : c.center.2.kind = .latent) (h : d.kind = .latent)
    (unique : ∀ b, (c.side b).2.kind.live → b = i)
    (can : able (c.side i).2 i) :
    ∃ m, bill c i m ∧ debt d i m < debt c.center.2 i m := by
  by_cases m : ∃ b, Seventeen.offer (read c) b
  · obtain ⟨b,q⟩ := m
    have a := unique b (real act.clean (Or.inl q))
    subst b
    exact ⟨none,q,paidMember act l h can q⟩
  have out := unpaid (c:=c) (fun b g => by rw [unique b g]; exact can)
    l (act.kind.symm.trans h) act.clean
  push Not at m
  rw [prefer,dite_eq_right (m _),dite_eq_right (m _)] at out
  obtain ⟨b,g,ask,no⟩ := activeOrder out
  have a := unique b (real act.clean (Or.inr (Or.inr ⟨g,ask⟩)))
  subst b
  exact ⟨some g,ask,paidArm act l h ask no⟩

end Traverse

end
end Gacs.Paper.Frontier
