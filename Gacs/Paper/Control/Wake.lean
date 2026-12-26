module

public import Gacs.Paper.Control.Put

/-! The G input of 15.16 and 17.2 traces actual occupations. Enumerate only branches reached by the one local update. Every nonadjacent erasure retains the initiating side as a witness. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level} (i : Input (S s))

def rightToMove (j : Bool) (k : Kind) :=
  (k = .germ ∧ gOrder i j) ∨ ∃ g, k = Fourteen.ext g (!j) ∧ dueExt i j g

inductive Wake : Edit s → Prop where
  | start : Wake (germStart i)
  | hold (w : Counter p₁) (p : w = loaded _ ∨ w = (waitStep true i.center.2.passive).2) :
      Wake ⟨i.center.2.core,i.center.2.death,w,0⟩
  | gone (j : Bool) (n : i.adjacent j = false) (a : (i.side j).2.kind.live) :
      Wake (disappear s)
  | member (j : Bool) (q : Seventeen.offer (read i) j) (a : i.adjacent j)
      (w : i.center.2.passive.val = 1) : Wake (installed i j q)
  | expand (j : Bool) (k : Kind) (x : Address s) (e : x.val = slot i j)
      (v : rightToMove i j k) (a : i.adjacent j)
      (h : Twelve.legal (animate (cells i).center ((cells i).side j) k x).toHead)
      (c : Fourteen.compatible ((cells i).side j) j k) :
      Wake ⟨⟨animate (cells i).center ((cells i).side j) k x,h⟩,fresh _,loaded _,0⟩

/-- A germ order always has a live donor. An extension order must
also come from a live port to authorize erasure. -/
theorem order_live (j : Bool) (k : Kind) (v : rightToMove i j k)
    (p : ∀ d, ¬(i.side d).2.kind.live → (i.side d).2 = blankData s) :
    (i.side j).2.kind.live := by
  rcases v with ⟨_,g,_,_⟩|⟨l,_,t⟩
  · change (i.side j).2.kind = .germ at g
    simp [g,Kind.live]
  by_contra a
  have h := t.1.2.2.2.1
  change (i.side j).2.repair.wish (!j) = _ at h
  rw [p j a] at h
  cases l <;> exact Kind.noConfusion h

/-- A passive order either respects its adjacent address and kind proof,
uses a fresh start for malformed proposals, or removes a nonadjacent blocker. -/
theorem receive_wake (j : Bool) (k : Kind) (v : rightToMove i j k)
    (p : ∀ d, ¬(i.side d).2.kind.live → (i.side d).2 = blankData s) :
    Wake i (receive i j k (germStart i)) := by
  unfold receive
  split
  · rename_i a
    split
    · dsimp only
      split
      · rename_i b
        exact .expand j k _ rfl v a b.1 b.2
      exact .start
    exact .start
  rename_i a
  exact .gone j (Bool.eq_false_iff.mpr a) (order_live i j k v p)

/-- Both orientations of Extend, Grow and Germ-grow are paid or guarded on input. -/
theorem plain_wake (p : ∀ d, ¬(i.side d).2.kind.live → (i.side d).2 = blankData s) :
    Wake i (plainOther i) := by
  unfold plainOther
  split
  · exact receive_wake i false _ (.inr ⟨false,rfl,by assumption⟩) p
  split
  · exact receive_wake i true _ (.inr ⟨false,rfl,by assumption⟩) p
  split
  · exact receive_wake i false _ (.inr ⟨true,rfl,by assumption⟩) p
  split
  · exact receive_wake i true _ (.inr ⟨true,rfl,by assumption⟩) p
  split
  · rename_i h;exact receive_wake i false _ (.inl ⟨rfl,h.1⟩) p
  split
  · exact receive_wake i true _ (.inl ⟨rfl,by assumption⟩) p
  split
  · exact .hold _ (.inl rfl)
  exact .start

theorem claim_live (p : ∀ d, ¬(i.side d).2.kind.live → (i.side d).2 = blankData s)
    {j : Bool} (c : growClaim i j) : (i.side j).2.kind.live := by
  by_contra a
  obtain ⟨g,q⟩ := c.2
  have h := q.2.2.2.1
  change (i.side j).2.repair.wish (!j) = _ at h
  rw [p j a] at h
  cases g <;> exact Kind.noConfusion h

theorem yield_wake (p : ∀ d, ¬(i.side d).2.kind.live → (i.side d).2 = blankData s)
    (j : Bool) {e : Edit s} (w : Wake i e) : Wake i (growYield i j e) := by
  unfold growYield
  split
  · rename_i c
    split
    · split
      · exact w
      exact .hold _ (.inl rfl)
    rename_i a
    exact .gone j (Bool.eq_false_iff.mpr a) (claim_live i p c)
  exact w

/-- The priority of a growth sender adds no new outcome. -/
theorem other_wake (p : ∀ d, ¬(i.side d).2.kind.live → (i.side d).2 = blankData s) :
    Wake i (other i) :=
  yield_wake i p false (yield_wake i p true (plain_wake i p))

/-- An adjacent qualified Member cannot bypass the recipient's actual passive timer. -/
theorem take_wake (j : Bool) (q : Seventeen.offer (read i) j) : Wake i (takeMember i j q) := by
  unfold takeMember
  split
  · exact .start
  split
  · rename_i a
    split
    · exact .member j q a (by assumption)
    exact .hold _ (.inr rfl)
  rename_i a
  have m : (i.side j).2.kind = .member := q.1.1
  exact .gone j (Bool.eq_false_iff.mpr a) (by simp [m,Kind.live])

/-- Every legal physical input has vacant fillers on its hidden sides. -/
theorem masked_pure (j : Bool) (u : ¬((masked i).side j).2.kind.live) :
    ((masked i).side j).2 = blankData s := by
  unfold masked at u ⊢
  dsimp only at u ⊢
  split
  · rename_i h
    rw [ite_eq_left h] at u
    contradiction
  rfl

def Pure := ∀ d, ¬(i.side d).2.kind.live → (i.side d).2 = blankData s

/-- Exhaustion of all the actual decisions at a latent center. -/
theorem change_latent (p : Pure i) (k : i.center.2.kind = .latent) :
    Wake i (change i) := by
  have w : Wake i (prefer i) := by
    unfold prefer
    split
    · apply take_wake
    split
    · apply take_wake
    exact other_wake i p
  simp only [change,k,reduceCtorEq,ite_false,ite_true,dormant]
  split
  · split
    · exact .start
    split
    · exact w
    split
    · exact .start
    exact .hold _ (.inr rfl)
  exact w

end

section
variable {s : Level} {i : Input (S s)} {e : Edit s}

/-- An installed Member comes from an eligible, adjacent bid on a due passive read. -/
theorem Wake.member_read (w : Wake i e) (l : i.center.2.kind = .latent)
    (c : e.kind = .member) :
    ∃ j, ∃ q : Seventeen.offer (read i) j,
      i.adjacent j ∧ i.center.2.passive.val = 1 ∧ e = installed i j q := by
  cases w with
  | start => exact False.elim (Kind.noConfusion (show Kind.germ = .member from c))
  | hold => exact False.elim (Kind.noConfusion (l.symm.trans c))
  | gone => exact False.elim (Kind.noConfusion (show Kind.vac = .member from c))
  | member j q a p => exact ⟨j,q,a,p,rfl⟩
  | expand j k _ _ v =>
    change k = .member at c
    rcases v with ⟨f,_⟩|⟨g,f,_⟩
    · exact False.elim (Kind.noConfusion (f.symm.trans c))
    cases g <;> exact False.elim (Kind.noConfusion (f.symm.trans c))

end
end Gacs.Paper.Control
