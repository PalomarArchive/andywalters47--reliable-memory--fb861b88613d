module

public import Gacs.Paper.Frontier.WorkBandDates
public import Gacs.Paper.Frontier.WorkBandFormat

/-! Retain a completed tape through capture. Even if another pitch
has entered the beginning of the next pass, that pitch cannot have
reset its work strip yet. The conclusion here is only about the
reset and active controls, without positing any external clock. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


theorem before_reset (s : Level) (r : Fin 3) (room : 400000000 ≤ s.plan.R)
    (low : resetAge s r < k) (high : k ≤ Wave.origin s r + Eval.span s + 2*s.Q) :
    (Live.clock s k).reset = false ∧
    ((Live.clock s k).march = true → resetAge s r + 1 < k) := by
  by_cases h : k ≤ resetAge s r + 18*s.Q
  · have a := clock_at s r room low.le h
    exact ⟨Bool.eq_false_iff.mpr (mt a.1.mp low.ne'),a.2.mp⟩
  have roomU := (interval s r room).2.2.2
  have roomQ := (stages s).1
  refine ⟨Bool.eq_false_iff.mpr ?_,fun _ => by omega⟩
  intro clash
  have tick : (k-s.compute) % Eval.span s = 2*Eval.unit s :=
    beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp clash).2
  rcases lt_or_ge k (Wave.origin s r + Eval.span s) with lt|ge
  · rw [Past.atTick s r k (le_self_add.trans low.le) lt] at tick
    unfold resetAge at low
    omega
  have lower : s.compute ≤ Wave.origin s r := Nat.le_add_right _ _
  have eq : k - s.compute = k - (Wave.origin s r + Eval.span s) + Eval.span s*(r.val+1) := by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm _ r.val]
    unfold Wave.origin at lower ge ⊢
    omega
  rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by unfold Eval.unit Eval.span at *;omega)] at tick
  omega

namespace Pass
variable {context : Prop} (g : Pass j o lo hi pivot r context)
include g

theorem retained (on : i < j.s.Q) (fromBoot : (g.boot i:Time) ≤ u)
    (endAt : u ≤ g.cut) :
    let c := command D.toTower j.n (j.h (point j o i) u)
    c.reset = false ∧ (c.march = true → resetAge j.s r + 1 < heightAt j o i u) := by
  have l := g.launch i on
  have lo' := (l.warm.le.trans fromBoot).trans endAt
  have lower : resetAge j.s r < heightAt j o i u :=
    (Nat.lt_succ_self _).trans_le (l.post.ge.trans
      (g.passage.strip.monotone on l.warm.le fromBoot (endAt.trans g.endDate)))
  have dist : heightAt j o i g.cut ≤ heightAt j o 0 g.cut+j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q)
      (g.passage.strip.rows _ ⟨le_self_add.trans lo',g.endDate⟩).2.1
      (Nat.zero_lt_of_lt on) i on (by omega) (by omega)
  have upper := g.passage.strip.monotone on (l.warm.le.trans fromBoot) endAt g.endDate
  change heightAt j o i u ≤ heightAt j o i g.cut at upper
  have high := g.maxAge
  exact before_reset (k:=heightAt j o i u) j.s r g.passage.room lower (by omega)

end Pass
end
end Gacs.Paper.Frontier.WorkBand
