module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveFinalTask

@[expose] public section

namespace Gacs.Paper.Uniform.Live.TailRails
open Eleven Twelve Thirteen Seventeen Twenty Access Template Parity
open scoped Classical Template.Eval Control
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
variable {s : Level} {i : Ten.Input View} {x : Face} {z : ℕ}


variable {n w : ℕ} (v : Visit) (c : Command v.s n w)

theorem commitBit (I : Ten.Input View) (march b : Bool) :
    held (run v.s I (v.commit c) march) b = Live.elect (pulses I.center.old.narrow b) := by
  let B (k : ℕ) := Slot.box k b
  let o := Gacs.Paper.Uniform.Live.Deck23.lanesOf v.s (ports I View.card) {}
  have m : o.move (B 4) = none :=
    (Prod.mk.inj (Gacs.Paper.Uniform.Live.Deck23.spared v.s (ports I View.card) Slot.hold b (by decide))).1
  have h₀ : sharedSlot (B 4) = true := by cases b <;> decide
  have h₁ : Ribbon.stored (B 4) = true := by cases b <;> decide
  have h₂ : lines I.center (B 5) = I.center.old.narrow (B 5) := by cases b <;> rfl
  have h₃ : lines I.center (B 6) = I.center.old.narrow (B 6) := by cases b <;> rfl
  have h₄ : lines I.center (B 7) = I.center.old.narrow (B 7) := by cases b <;> rfl
  have op : ((v.commit c).assign o).action (B 4) =
      .vote (none,B 5) (none,B 6) (none,B 7) := by
    cases a : c.fromMail.isSome <;> cases b <;> simp only [Visit.commit,a,Bool.false_eq_true,↓reduceIte] <;> rfl
  have move : ((v.commit c).assign o).move (B 4) = none := by
    cases a : c.fromMail.isSome <;> simp only [Visit.commit,a,Bool.false_eq_true,↓reduceIte] <;> exact m
  change weave I (visible (merge (mirror ((v.commit c).assign o)) {}) (fun j => (I.side j).head.live))
    (B 4) = Live.majority (I.center.old.narrow (B 5)) (I.center.old.narrow (B 6)) (I.center.old.narrow (B 7))
  simp [weave,visible,merge,mirror,move,op,h₀,h₁,actBit,atSide,screen,absent,h₂,h₃,h₄]

theorem commitStable (I : Ten.Input View) (march b : Bool) :
    pulses (run v.s I (v.commit c) march) b = pulses I.center.old.narrow b := by
  funext r
  fin_cases r <;> cases b <;> rfl

def preserves (s : Level) (job : Task) :=
  job.pending = none ∧ ∀ i march b, held (run s i job march) b = held i.center.old.narrow b

theorem blankStable (s : Level) : preserves s blank := ⟨rfl,rest s⟩

theorem restored (k : ℕ) : preserves v.s (v.restore c k) := by
  rw [Visit.restore]
  split
  · exact blankStable _
  · exact ⟨rfl, fun I m b => leg _ _ _ _ _ (spreadSafe b _ _ _ _ _ _ (by decide))⟩

theorem displayed (k : ℕ) : preserves v.s (v.displays k) := by
  rw [Visit.displays]
  split
  · dsimp only
    refine ⟨rfl, fun I m b => leg _ _ _ _ _ (spreadSafe b _ _ _ _ _ _ ?_)⟩
    unfold Slot.temp Slot.hold;omega
  · exact blankStable _

theorem late (t : ℕ) (paid : 3*v.passCost + v.gap + v.s.Q ≤ t) :
    preserves v.s (v.after c t) := by
  rw [Visit.after,ite_eq_right (by omega)]
  dsimp only
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  split
  · exact blankStable _
  split
  · exact restored _ _ _
  exact displayed _ _

theorem paid (t : ℕ) (a : 3*v.passCost + v.gap ≤ t)
    (b : t < 3*v.passCost + v.gap + v.s.Q) :
    v.after c t = v.commit c := by
  rw [Visit.after,ite_eq_right (by omega)]
  dsimp only
  rw [ite_eq_right (by omega),ite_eq_left (by omega)]

end
end Gacs.Paper.Uniform.Live.TailRails
