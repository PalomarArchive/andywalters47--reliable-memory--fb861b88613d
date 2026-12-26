module

public import Gacs.Paper.Uniform.LiveMailLanding
public import Gacs.Paper.Uniform.LiveMailRelease

/-! §18.1. The empty cell crossing the seam separates two
sweeps. Until it arrives, the old receipts stay at their own
addresses. On the first sweep every old mailbox is blank. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Mail
open Twelve
noncomputable section

def index (s : Level) (t : ℕ) (j : ℤ) :=
  max j (rank s t (s.Q+j))

def landed (s : Level) (k : Bool) (old : Option Data) (g : Data) (t : ℕ) (j : ℤ) : Letter :=
  if (t:ℤ) ≤ j then old.map (fun o => mark s k true o j)
  else if (t:ℤ) = j+1 then none else some (mark s k true g (index s t j))

structure Receiving (s : Level) (k : Bool) (f : Field) (u : Ten.Input Card)
    (old : Option Data) (g : Data) (t : ℕ) (j : ℤ) : Prop where
  bounds : within s j
  position : u.center.here.addr = place s k j
  time : t < period s
  center : u.center.mail k true f = landed s k old g t j
  behind : (incoming s u k true f).letter = landed s k old g t (j-1)
  ahead : forward s u k true f = if j+1 < s.Q then landed s k old g t (j+1) else none
  same : j+1 < s.Q → edge s u.center.here (u.side k).here k (u.adjacent k) = .same

namespace Receiving
variable {s : Level} {k : Bool} {j : ℤ} {f : Field} {u : Ten.Input Card}
    {old : Option Data} {g : Data} {t : ℕ} (r : Receiving s k f u old g t j)
include r

theorem prior (early : (t:ℤ) < j) :
    destination s u k f = landed s k old g (t+1) j := by
  have b := r.bounds
  have i : within s (j-1) := ⟨by omega,by have := b.2;omega⟩
  have p := r.center
  have q := r.behind
  have x := r.ahead
  rw [landed,ite_eq_left early.le] at p
  rw [landed,ite_eq_left (by omega)] at q
  rw [landed,ite_eq_left (by omega)]
  cases old with
  | none => exact idleLand q p
  | some o =>
    change u.center.mail k true f = some (mark s k true o j) at p
    change (incoming s u k true f).letter = some (mark s k true o (j-1)) at q
    refine priorLand p q ?_ (fun l => ?_) ?_
    · rw [x]
      split
      next h =>
        have y : within s (j+1) := ⟨by omega,h⟩
        rw [landed,ite_eq_left (by omega)]
        exact (compare _ _ _ o o b y (by omega)).1
      rfl
    · rw [goes _ _ r.position b l,decide_eq_true le_rfl]
    rw [goes _ _ r.position i k,decide_eq_false (by omega)]

theorem hole (d : (t:ℤ) = j) :
    destination s u k f = landed s k old g (t+1) j := by
  rw [landed,ite_eq_right (by omega),ite_eq_left (by omega)]
  apply clearLand
  · rw [r.behind,landed,ite_eq_right (by omega),ite_eq_left (by omega)]
  intro q y
  rw [r.center,landed,ite_eq_left d.le] at y
  cases old with
  | none => contradiction
  | some o =>
    cases y
    exact r.position.trans (target _ _ o r.bounds).symm

theorem first (d : (t:ℤ) = j+1) :
    destination s u k f = landed s k old g (t+1) j := by
  have b := r.bounds
  unfold within at b
  have y : index s t (j-1) = (s.Q:ℤ)-1 := by unfold index rank; omega
  have z : index s (t+1) j = (s.Q:ℤ)-1 := by unfold index rank; omega
  have u₀ : within s ((s.Q:ℤ)-1) := by unfold within; omega
  rw [landed,ite_eq_right (by omega),ite_eq_right (by omega),z]
  apply newLand
  · rw [r.behind,landed,ite_eq_right (by omega),ite_eq_right (by omega),y]
  · rw [r.center,landed,ite_eq_right (by omega),ite_eq_left d]
  rw [goes _ _ r.position u₀ k,decide_eq_true (by omega)]

end Receiving

end
end Gacs.Paper.Uniform.Live.Mail

