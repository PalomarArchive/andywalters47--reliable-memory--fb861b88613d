module

public import Gacs.Paper.Time19.PressureRipeRangeGerm
public import Gacs.Paper.Time19.PressureInbound
public import Gacs.Paper.Time19.PressureRipeRangePrice
public import Gacs.Paper.Frontier.DuetArmStart

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
open Control
open Ten (Input)
set_option maxRecDepth 4096
set_option maxHeartbeats 750000
noncomputable section

open Time19.Chase Time19.Chase.Pressure Time19.Chase.Pressure.Ripe
open Seventeen.Locus Gap15 Cradle Cradle.Glass Ribbon
variable {g : Goal} {j : MachineStage g} {o c x : ℤ} {v t q r : Time}

open Stage Cradle.Splice Ridge
variable {D : Bool} {s : Level} {i : Address j.s}


variable {z : Control.D s} {w : Input (Control.S s)} {l : ℤ}

/-- Every live channel beyond Compute must pay the actual death
clock or else point to a sibling with the same work period. -/
theorem spendOrLink (call : Follows w z) (old : w.center.2.kind = .channel D)
    (new : z.kind = .channel D) (late : s.compute < w.center.2.repair.age.val)
    (young : w.center.2.repair.age.val < growAt s) :
    Fourteen.left w.center.2.death = Fourteen.left z.death + 1 ∨
    ((cells w).adjacent D ∧ ((cells w).side D).kind.live ∧
      Thirteen.sameWork (cells w).center ((cells w).side D) D) := by
  have live : w.center.2.kind.live := by rw [old];exact ⟨by simp,by simp⟩
  have alive : z.kind.live := by rw [new];exact ⟨by simp,by simp⟩
  have kind : (cells w).center.kind = .channel D := old
  have age : (cells w).center.age.val = w.center.2.repair.age.val := rfl
  by_cases ok : supportsAt (cells w) D
  · have step := ok.1.2
    refine .inr ⟨ok.1.1,step.2.1,step.2.2.1.resolve_right ?_⟩
    intro broke
    have lt := Control.before_turn young
    rcases broke.crossing with h|h
    · have zero := h.2.1
      omega
    have last := h.2.2
    omega
  left
  have risk : ¬ Control.covered (cells w).center D := by
    simp [Control.covered,protectedNow,kind,Twelve.extension,age,not_le.mpr late,not_lt.mpr young.le]
  have pay : Control.charged w :=
    .inr (.inr (.inl ⟨D,ok,.inl risk,.inr (.inl (by simp [old]))⟩))
  exact Fourteen.drops _ (by decide) (call.countdown live alive pay)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk

