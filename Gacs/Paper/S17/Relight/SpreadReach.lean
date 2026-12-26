module

public import Gacs.Paper.S17.Relight.SpreadSeed
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. One retained address forces the next one by the marking deadline. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace RecoveryWindow
variable {e : j.RecoveryWindow}



namespace Spread
variable {u w z : Time} {dir : Bool} {n : ℕ}


variable (h : StripOn j x a b)
include h

/-- From a certified position, force a local meeting and transmit
the address to the physical neighbour. No precomputed address, grant
or earlier membership is required there. -/
theorem StripOn.reach (f : funded j.s) (on : k < j.s.Q) (grid : m < j.s.Q)
    (inside : if dir then k+1 < j.s.Q else 0 < k)
    (next : near j.A (Seventeen.baseAt j.A x k) dir = Seventeen.baseAt j.A x m)
    (step : (m:ℤ) = (k:ℤ) + sign dir)
    (early : a ≤ u) (room : u+3200300*j.s.high ≤ b)
    (seed : here j x k u) : here j x m (u+3200300*j.s.high) := by
  have bounds : u ∈ Set.Icc a b := ⟨early,le_self_add.trans room⟩
  have source := h.run on bounds seed
  have all (t) (d : t ∈ Set.Icc u (u+3200300*j.s.high)) :=
    h.stable f on bounds seed (t:=t) ⟨d.1,d.2.trans room⟩
  obtain ⟨z,d,meet⟩ := Slow.contact_in (dir:=dir) ((h.safe k on).narrow early le_rfl)
    source le_rfl room (fun t d => (all t d).facing (dir:=dir) on inside)
  have time : z ∈ Set.Icc a b := ⟨early.trans d.1,d.2.trans room⟩
  have back : near j.A (Seventeen.baseAt j.A x m) (!dir) =
      Seventeen.baseAt j.A x k := by rw [←next,opposite_pitch]
  have claim := actual_peer (j:= !dir) (h.safe m grid) j.ground (j.protocol f).table
    time.1 time.2 (h.age m grid)
  rw [back,Bool.not_not] at claim
  unfold contact at meet
  rw [next] at meet
  have here₀ := all z d
  have member₀ := claim here₀.1 (here₀.facing (dir:=dir) on inside) meet
  exact h.stable f grid time (here₀.transmit member₀ meet step) ⟨d.2,room⟩

/-- Propagate from a witness within radius n, whichever side it
lies on. The seed may be different at every requested address. -/
theorem StripOn.toDistance (f : funded j.s) (n : ℕ) (room : Slow.date j a n ≤ b)
    (on : k < j.s.Q) (grid : m < j.s.Q) (seed : here j x m a)
    (l : k ≤ m+n) (r : m ≤ k+n) : here j x k (Slow.date j a n) := by
  induction n generalizing k with
  | zero =>
    have : m = k := by omega
    simpa only [Slow.date,Nat.cast_zero,zero_mul,add_zero,this] using seed
  | succ n ih =>
    rw [Slow.tick] at room ⊢
    have time := le_self_add.trans room
    rcases lt_trichotomy m k with left|same|right
    · obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact h.reach (dir:=true) f (k:=w) (by omega) on on (forward_site ..)
        (by simp [sign]) le_self_add room (ih time (by omega) (by omega) (by omega))
    · subst m
      exact h.stable f on ⟨le_rfl,le_self_add.trans time⟩ seed
        ⟨le_self_add.trans le_self_add,room⟩
    exact h.reach (dir:=false) f (k:=k+1) (by omega) on (Nat.succ_pos k)
      (prior_site ..) (by simp [sign]) le_self_add room (ih time (by omega) (by omega) (by omega))
end Spread
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
