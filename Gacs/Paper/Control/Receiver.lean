module

public import Gacs.Paper.Control.Adverts
public import Gacs.Paper.Control.Inheritance

/-! An actual offered Member bid gives every branch of the 17.2 service calculation, including the extra germ switch, both stages of live Die, and failure to align. This is the receiving side of the common control table. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level} {i : Input (S s)} {d : D s}

/-- On every occupied edit the station is read directly from the selected branch. -/
theorem Follows.station (a : Follows i d) (k : (change i).kind ≠ .vac) :
    d.station = (change i).station := by
  obtain ⟨x,rfl⟩ := a.writes
  rw [put_station,update,commit_station _ _ k]

/-- A winning Member bid makes a live nonmember take exactly its next two-stage Die action,
even at the cut where Finish could otherwise preempt that action. -/
theorem Follows.liveReply (a : Follows i d) (l : i.center.2.kind.live)
    (b : i.center.2.kind ≠ .member) (j : Bool) (q : Seventeen.offer (read i) j) :
    d.station = actualReply (read i) j i.center.2.station := by
  have g : pressure i := ⟨b,.inl ⟨j,q⟩⟩
  have y : charged i := .inl g
  have z : ¬ending i := fun e => e.2.1 g
  have k : i.center.2.station.kind ≠ .latent := l.2
  have t : (change i).kind ≠ .vac := by rw [← a.kind]; exact a.remains l
  rw [a.station t,change,ite_eq_right l.1,ite_eq_right l.2,living,timerOut,ite_eq_left y,
    actualReply,ite_eq_right k,respond,clear_weaker _ _ _ q l b]
  change _ = match Fourteen.next i.center.2.death with
    | none => Station.mk .latent i.center.2.death (loaded p₁)
    | some w => Station.mk i.center.2.kind w i.center.2.passive
  cases t : Fourteen.next i.center.2.death with
  | none => rfl
  | some w =>
    dsimp only
    rw [ite_eq_right z]
    rfl

/-- On a latent target a winning Member bid selects the actual latent reply,
including the exact terminal write of the passive counter. -/
theorem Follows.latentReply (a : Follows i d) (l : i.center.2.kind = .latent)
    (j : Bool) (q : Seventeen.offer (read i) j)
    (auth : i.adjacent j = true ∨ clears i) :
    d.station = actualReply (read i) j i.center.2.station := by
  have k : i.center.2.station.kind = .latent := l
  have n : i.center.2.kind ≠ .vac := by simp [l]
  obtain ⟨x,rfl⟩ := a.writes
  rw [put_station,update,change,ite_eq_right n,ite_eq_left l,dormant_winner i l j q auth,
    actualReply,ite_eq_left k,passive_effect _ _ _ q l]
  unfold takeMember
  change _ = if i.center.2.death.dying = false then _
    else if i.adjacent j then (if i.center.2.passive.val = 1 then _ else _) else _
  by_cases b : i.center.2.death.dying = false
  · rw [ite_eq_left b,ite_eq_left b]
    rfl
  simp only [ite_eq_right b]
  cases h : i.adjacent j
  · rfl
  simp only [ite_true]
  by_cases w : i.center.2.passive.val = 1
  · simp only [ite_eq_left w]
    rw [ite_eq_left (show (read i).adjacent j = true from h)]
    rfl
  simp only [ite_eq_right w]
  have o : (waiting i).kind ≠ .vac := n
  rw [commit_station _ _ o]
  change Station.mk i.center.2.kind _ _ = _
  rw [l]
  rfl

/-- The winning receiver consumes precisely the same bid for both phases of an obstruction. -/
theorem Follows.reply (a : Follows i d) (l : i.center.2.kind ≠ .vac)
    (b : i.center.2.kind ≠ .member) (j : Bool) (q : Seventeen.offer (read i) j)
    (auth : i.center.2.kind = .latent → i.adjacent j = true ∨
      ∃ k, i.adjacent k = false ∧ canGive ((read i).side k) k ∧
        settled ((i.side k).2.req (!k))) :
    d.station = actualReply (read i) j i.center.2.station := by
  by_cases m : i.center.2.kind = .latent
  · apply a.latentReply m j q
    rcases auth m with aligned|⟨k,far,g,y⟩
    · exact Or.inl aligned
    have mem : (i.side k).2.kind = .member := g.1
    refine Or.inr ⟨k,far,by simp [mem,Kind.live],g.2.2.2.2.2.2.1,y,?_⟩
    by_cases doom : (i.side k).2.core.val.doomed = true
    · exact Or.inr (le_of_not_gt (fun n => g.2.2.2.2.2.1 ⟨doom,n⟩))
    exact Or.inl ⟨mem,Bool.eq_false_iff.mpr doom⟩
  exact a.liveReply ⟨l,m⟩ b j q

/-- The service, vacancy birth and cooldown tests used by 17.2 hold on the same transition. -/
theorem fills (up : s.n ≠ 0) (r : Rates s) (h : History ℤ (S s)) :
    Fills (scene r h) (issuer r) (portal r) where
  kind _ := rfl
  vacancy _ _ _ := vac_clean _
  rule := by
    intro u v e w
    exact (follows w).birth (by change u.center.2.kind = .vac; rw [e]; rfl)
  act := by
    intro _ _ _ q l p
    exact (follows q).reply l p
  bids := by
    constructor
    · intro w x v q l y
      have a := follows q
      obtain ⟨_,_,_,e,_⟩ := (change_latent _ a.clean l).member_read l (a.kind.symm.trans y)
      exact e
    intro w x v q l j y
    exact ((follows q).wish l j y).2.1
  bold := fun _ _ _ q l j y => decide_eq_true (member_bold _ j ((follows q).called l j y))
  own _ := rfl
  keep := keep_of _ fun _ _ _ l b q => (follows q).inherits l b
  full low := (up low).elim
  start := by
    rintro u v a p ⟨w,rfl,q⟩
    have f := (follows q).fresh (by_contradiction a) p
    refine ⟨⟨f.1,?_⟩,?_,fun i => ?_⟩
    · change v.2.death.dying = false
      rw [f.2.1]
      rfl
    · change v.2.passive.val ≠ 1
      rw [f.2.2.1]
      decide
    change (if (v.2.req i).on then 0 else (v.2.req i).wait.val) = _
    rw [f.2.2.2]
    rfl

end
end Gacs.Paper.Control
