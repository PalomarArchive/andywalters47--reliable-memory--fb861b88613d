module

public import Gacs.Paper.Control.Mask

/-! The delayed 14.22 writer and simultaneous fast and slow Die clocks in 15.1. A stale slow counter cannot preempt the shared announcement service. The priority charge on marked members ensures the longer call cannot reach its terminal phase first. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level} {i : Input (S s)} {d : D s}

/-- A fresh activation loads the whole clear delay. -/
theorem Follows.loaded (a : Follows i d) (k : i.center.2.kind = .latent)
    (m : d.kind = .member) : d.release = Twelve.loaded releaseDelay := by
  obtain ⟨x,rfl⟩ := a.on (by simp [m])
  rw [put_release]
  have n : ¬continuing i (change i) := fun b => b.1.2 k
  exact ite_eq_right n

/-- All four components of Control-decay are updated from the same old record. -/
theorem Follows.service (a : Follows i d) (l : i.center.2.kind.live)
    (m : d.kind.live) :
    Gap15.clearStep (read i) i.center.2.markWait i.center.2.release =
      (d.repair.healing,d.repair.decaying,d.markWait,d.release) := by
  have c : continuing i (change i) := ⟨l,a.kind ▸ m⟩
  have v : (change i).healing = (controlStep i).1 := by
    rcases (a.survivor l m).2 with ⟨_,e⟩ | ⟨_,_,e⟩
    · exact congrArg Edit.healing e
    · exact congrArg Edit.healing e
  have t : (assembled i (change i)).kind.live := c.2
  obtain ⟨x,rfl⟩ := a.on m.1
  rw [put_repair,put_markWait,put_release,← service_eq]
  have q : (assembled i (change i)).repair.healing = (controlStep i).1 :=
    (ite_eq_left t).trans v
  rw [q]
  change controlStep i = (_,_,_,_)
  simp only [assembled,D.repair,c,ite_true]

/-- Under a live exposure 14.22 agrees exactly with the charged three-register control action. -/
theorem Follows.control (a : Follows i d) (l : i.center.2.kind.live)
    (m : d.kind.live) (u : anyExposed (read i)) :
    Gap15.repairControl (read i) i.center.2.markWait =
      (d.repair.healing,d.repair.decaying,d.markWait) := by
  have h := a.service l m
  have p := (Gap15.slow_mark _ i.center.2.markWait u).1
  simp only [Gap15.clearStep,u,not_true_eq_false,false_and,decide_false,
    waitStep,Bool.not_false,Bool.true_or,ite_true,Bool.false_eq_true,ite_false,
    Prod.mk.injEq] at h
  exact Prod.ext (p.trans h.1) (Prod.ext h.2.1 h.2.2.1)

/-- At a Member the active part of simultaneous 15.1 uses the original exposure test. -/
theorem member_marks (h : i.center.2.kind = .member) :
    marksKill i ↔ decayCall (read i) := by
  exact and_congr Iff.rfl (exists_congr fun j => member_edge _ j h)

/-- The lower bound on the slow counter is small enough for a full reset. -/
theorem can_load (d : D s) : Fourteen.left d.death ≤ p₂ := by
  have e := (Fourteen.range d.death (by decide)).2
  exact e.trans (by decide)

/-- One advancement of both timers decreases the effective slow count exactly once. -/
theorem spent {x y : D s} (c : Fourteen.next x.death = some y.death)
    (p : y.slowWait = (waitStep true x.slow.wait).2) :
    Fourteen.next x.slow = some y.slow := by
  have t := Fourteen.drops _ (by decide) c
  have g := (Fourteen.range y.death (by decide)).1
  have e : 1 < x.slow.wait.val :=
    lt_of_lt_of_le (show 1 < Fourteen.left x.death by omega) (le_max_right _ _)
  have q : (waitStep true x.slow.wait).2.val = x.slow.wait.val-1 := by
    simp [waitStep,show x.slow.wait.val ≠ 0 by omega,show x.slow.wait.val ≠ 1 by omega]
  have h : Fourteen.left y.death ≤ y.slowWait.val := by
    rw [p,q]
    have v : Fourteen.left x.death ≤ x.slow.wait.val := le_max_right _ _
    omega
  have n : y.slow.wait = (waitStep true x.slow.wait).2 := by
    apply Fin.ext
    exact (max_eq_left h).trans (congrArg Fin.val p)
  rw [(Fourteen.announce x.slow rfl).2,decide_eq_false (by omega),← n]
  rfl

/-- An inactive slow timer is genuinely reset in the committed output. -/
theorem reset_slow {y : D s} (p : y.slowWait = loaded p₂) :
    y.slow = Fourteen.fresh p₂ := by
  have n : y.slow.wait = loaded p₂ := by
    apply Fin.ext
    change max y.slowWait.val (Fourteen.left y.death) = _
    rw [p]
    exact max_eq_left (can_load y)
  exact congrArg (fun z => Timer.mk false z) n

/-- Every marked exposure of a Member simultaneously charges the original fast phase. -/
theorem Follows.charges (a : Follows i d) (k : i.center.2.kind = .member) (m : d.kind.live)
    (u : anyExposed (read i)) (v : i.center.2.decaying = true) :
    Fourteen.next i.center.2.death = some d.death :=
  a.countdown (by simp [k,Kind.live]) m
    (.inr (.inr (.inr (.inl ((member_marks k).mpr ⟨v,u⟩)))))

/-- The longer concurrent 15.1 timer always takes the correct action at a continued Member. -/
theorem Follows.decay (a : Follows i d) (k : i.center.2.kind = .member) (m : d.kind.live)
    (u : anyExposed (read i)) :
    (Fifteen.decay (read i) i.center.2.slow).2 = some d.slow := by
  have c : continuing i (change i) := ⟨by simp [k,Kind.live],a.kind ▸ m⟩
  have y : d.slowWait = slowStep i := by
    obtain ⟨x,rfl⟩ := a.on m.1
    unfold put
    split
    · exact False.elim (c.2.1 (by assumption))
    exact ite_eq_left c
  rw [slowStep,decide_eq_decide.mpr (member_marks k)] at y
  by_cases w : i.center.2.decaying = true
  · have f : decayCall (read i) := ⟨w,u⟩
    rw [decide_eq_true f] at y
    rw [(active_decay _ (Twelve.loaded p₂) _ u w).2.2]
    exact spent (a.charges k m u w) y
  have f : ¬decayCall (read i) := fun h => w h.1
  rw [decide_eq_false f] at y
  rw [Fifteen.decay,ite_eq_right f,reset_slow (y := d) y]

end
end Gacs.Paper.Control
