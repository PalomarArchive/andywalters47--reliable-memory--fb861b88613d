module

public import Gacs.Paper.Frontier.HueSender

/-! §§14.6, 14.16, 21.12. A dormant cell which sees a germ of the other color, and has no arm or member order from a cell on its own
grid, does not wait. After one call it is a germ with fresh clocks, or it is gone. -/

@[expose] public section

namespace Gacs.Paper.Control
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen
open Ten (Input)
open scoped Classical
noncomputable section
variable {s : Level} {i : Input (S s)} {d : D s}

/-- An edit which does not leave the cell dormant or solid. -/
def Awake (e : Edit s) : Prop := e.kind = .vac ∨ e.kind = .germ

theorem start_awake : Awake (germStart i) := .inr rfl

theorem away_awake : Awake (disappear s) := .inl rfl

theorem receive_far {j : Bool} {k : Kind} {e : Edit s} (off : ¬i.adjacent j = true) : Awake (receive i j k e) := by
  unfold receive
  rw [ite_eq_right off]
  exact away_awake

theorem receive_germ {j : Bool} {e : Edit s} (a : Awake e) : Awake (receive i j .germ e) := by
  unfold receive
  split
  · split
    · dsimp only
      split
      · exact .inr rfl
      exact a
    exact a
  exact away_awake

theorem wakes (lat : i.center.2.kind = .latent) (odd : strange i)
    (none : ∀ j, i.adjacent j = true → ¬Seventeen.offer (read i) j ∧ ∀ g, ¬extRequest i j g) : Awake (change i) := by
  have old : i.center.2.kind ≠ .vac := by rw [lat]; decide
  have take (j : Bool) (q : Seventeen.offer (read i) j) : Awake (takeMember i j q) := by
    unfold takeMember
    split
    · exact start_awake
    rw [ite_eq_right fun a => (none j a).1 q]
    exact away_awake
  have far (j g : Bool) (q : extRequest i j g) : ¬i.adjacent j = true := fun a => (none j a).2 g q
  have claimed (j : Bool) (e : Edit s) (q : growClaim i j) : growYield i j e = disappear s := by
    obtain ⟨_,g,r⟩ := q
    unfold growYield
    rw [ite_eq_left ⟨‹_›,g,r⟩,ite_eq_right (far j g r)]
  have free (j : Bool) (e : Edit s) (q : ¬growClaim i j) : growYield i j e = e := by
    unfold growYield
    rw [ite_eq_right q]
  have rest : Awake (other i) := by
    unfold other
    by_cases a : growClaim i false
    · rw [claimed _ _ a]; exact away_awake
    rw [free _ _ a]
    by_cases b : growClaim i true
    · rw [claimed _ _ b]; exact away_awake
    rw [free _ _ b]
    unfold plainOther
    split
    · rename_i h; exact receive_far (far _ _ h.1)
    split
    · rename_i h; exact receive_far (far _ _ h.1)
    split
    · rename_i h; exact receive_far (far _ _ h.1)
    split
    · rename_i h; exact receive_far (far _ _ h.1)
    split
    · exact receive_germ start_awake
    split
    · exact receive_germ start_awake
    split
    · rename_i h
      obtain ⟨dying,j,g,q⟩ := h
      cases j
      · exact (a ⟨by simpa using dying,g,q⟩).elim
      exact (b ⟨by simpa using dying,g,q⟩).elim
    exact start_awake
  have pick : Awake (prefer i) := by
    unfold prefer
    split
    · exact take _ _
    split
    · exact take _ _
    exact rest
  unfold change
  rw [ite_eq_right old,ite_eq_left lat]
  unfold dormant
  split
  · split
    · exact start_awake
    split
    · exact pick
    exact start_awake
  exact pick

/-- A germ made from a dormant cell has fresh clocks. -/
theorem Follows.wakes_fresh (a : Follows i d) (lat : i.center.2.kind = .latent) (germ : d.kind = .germ)
    (src : ∀ j, i.adjacent j = true → (i.side j).2.kind = .germ → (i.side j).2.repair.wish (!j) = .germ →
      (i.side j).2.core.val.age.val + 48 < s.U) : reserve d 48 := by
  have l : d.kind.live := by simp [germ,Kind.live]
  have out : (change i).kind = .germ := a.kind ▸ germ
  have data : (change i).death = Fourteen.fresh p₁ ∧ (change i).core.val.age.val + 48 < s.U := by
    have w := change_latent _ a.clean lat
    generalize change i = e at w out
    cases w with
    | start =>
      refine ⟨rfl,?_⟩
      change 0+48 < s.U
      have := (stages s).1
      unfold Level.U
      omega
    | hold => exact False.elim (Kind.noConfusion (lat.symm.trans out))
    | gone => exact False.elim (Kind.noConfusion (show Kind.vac = .germ from out))
    | member => exact False.elim (Kind.noConfusion (show Kind.member = .germ from out))
    | expand j k _ _ q side _ _ =>
      rcases q with ⟨_,v⟩|⟨t,k',_⟩
      · exact ⟨rfl,src j side v.1 v.2.1⟩
      have : k = .germ := out
      rw [this] at k'
      cases t <;> exact False.elim (Kind.noConfusion k')
  have ages := congrArg Head.age (a.head l.1)
  have eq : d.death = (change i).death := by
    obtain ⟨x,rfl⟩ := a.on l.1
    rw [put_death]
    rfl
  refine ⟨l,?_,Or.inr ?_⟩
  · rw [eq,data.1]; decide
  rw [show d.core.val.age = (change i).core.val.age from ages]
  exact data.2

#print axioms wakes
#print axioms Follows.wakes_fresh
end
end Gacs.Paper.Control
