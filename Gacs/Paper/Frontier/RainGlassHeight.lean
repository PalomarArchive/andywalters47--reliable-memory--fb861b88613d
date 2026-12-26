module

public import Gacs.Paper.Frontier.RainGlassYoungGoal

/-! First correction from age zero. A farther adjacent member anywhere below Compute blocks it even without an ordinary sibling clock. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}
open Splice
variable {b : Bool} {u v₀ w : Time} {r : ℕ}
open Ribbon RS
variable {l : Fin 3} {z : ℕ}
open Gap15 Seventeen.Locus
variable {h : Time}
def nearYoung {s : Level} (i : Ten.Input (Control.S s)) :=
  ∀ r, i.adjacent r → Matched (Control.cells i).center ((Control.cells i).side r) r →
    ¬endCell r (Control.cells i).center.toHead → ((Control.cells i).side r).age.val < s.compute

theorem half (s : Level) : 2*s.compute < s.U := by
  have := (stages s).1
  unfold Level.U Level.stop Level.growing Level.process Level.compute
  omega

theorem firstReverse {s : Level} {i : Ten.Input (Control.S s)} (links : nearYoung i)
    (start : (Control.cells i).center.age.val = 0)
    (sync : Seventeen.moves (Control.pulseRead i) i.center.2.depth) :
    i.center.2.raise = true := by
  obtain ⟨j,_,_,_,both,_,rear,front,_⟩ := sync
  obtain ⟨r,away,h⟩ := Stage.outer_port (x:=(Control.cells i).center) (y:=(Control.cells i).side)
    (fun k => (both k).2)
  have up : 0 < jump i.center.2.raise (Control.cells i).center ((Control.cells i).side r) := by
    by_cases eq : r = j
    · subst r; exact front
    have e : r = !j := by cases r <;> cases j <;> simp_all
    rw [e]; exact lt_of_lt_of_eq (by decide : (0:ℤ) < 1) rear.symm
  have young := links r (both r).1 (both r).2 away
  have := half s
  have gap := Fourteen.direct_offset (Control.cells i).center.age
    ((Control.cells i).side r).age (by omega) (by omega)
  by_contra bad
  rw [jump,gap,Seventeen.signed,ite_eq_right bad] at up
  unfold Thirteen.ahead at h
  omega

/-- An active call on the old member, if it survives, increases
the ordinary age by at most one including possible Heal-sync. -/
theorem earlyHeight {p : Design} {d : ℝ} (j : Stage p d)
    {i : Ten.Input (Control.S j.s)} {z : Control.D j.s} (e : Control.Follows i z)
    (m : i.center.2.kind = .member) (links : nearYoung i)
    (early : (Control.cells i).center.age.val < j.s.U-1)
    (k : z.kind = .member) : z.repair.age.val ≤ (Control.cells i).center.age.val + 1 := by
  have l : i.center.2.kind.live := by rw [m]; trivial
  rcases ordinary_upper (j.unit_on e m k) with done|rev
  · exact done
  have wrong := (cut_offset rev.2 rev.1).2
  change offset (Control.cells i).center.age z.repair.age = -1 at wrong
  have live : z.kind.live := by rw [k]; trivial
  have age := congrArg Head.age (e.head live.1)
  rcases (e.survivor l live).2 with ⟨_,f⟩|⟨cut,_,_⟩
  · rw [f] at age
    change z.repair.age = Control.ageOut i at age
    rw [age,Control.ageOut] at wrong
    split at wrong
    · rw [Control.rephase] at wrong
      split at wrong
      · rename_i sync
        split at wrong
        · rw [adjusted,firstReverse links rev.1 sync] at wrong
          exact False.elim (by revert wrong; decide)
        rw [(offset_zero _ _).mpr rfl] at wrong
        omega
      rw [(offset_zero _ _).mpr rfl] at wrong
      omega
    rw [Control.movement,Control.marchStep_eq] at wrong
    have inc := (march_amount (Control.cells i) i.center.2.marchWait).2.1
    exact False.elim ((not_le.mpr (show (-1:ℤ) < 0 by decide)) (wrong ▸ inc))
  exact False.elim (early.ne cut.1)



end
end Gacs.Paper.Frontier.Cradle.Glass



