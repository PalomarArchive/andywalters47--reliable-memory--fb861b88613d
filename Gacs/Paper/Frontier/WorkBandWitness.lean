module

public import Gacs.Paper.Frontier.WorkBandCopy

/-! §19.5. Define the two timed adjacency observations and locate each physical load relative to Legalize. -/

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

namespace Loading
open Systematic
variable {c : Live.Visit} {d k h : ℕ}

def dataSlot : Fin 3 → Fin 5 := ![1,0,3]
def receivesAt (j : Stage D δ) (o : ℤ) (lo hi : Time) (i : ℕ) (r : Fin 3)
    (side : Bool) (expected : Bool) :=
  ∀ ⦃u t : Time⦄, lo < u → t ≤ hi → PhysicalRead j.A (point j o i) u t →
    heightAt j o i u+1 = copyEnd (localVisit j.s i) r (portSlot side) →
    heightAt j o i t = copyEnd (localVisit j.s i) r (portSlot side) →
    (Caller.bank D.toTower j.n (j.h (point j o i) u)).narrow (Live.Ribbon.arg side) = expected

theorem delay (s : Level) (i : ℕ) (r : Fin 3) (z : Fin 5) (big : 400000000 ≤ s.plan.R) :
    Warp.ready (localVisit s i) + 2 ≤ copyEnd (localVisit s i) r z := by
  let V := localVisit s i
  have base : Warp.ready V ≤ Wave.origin s r + Eval.unit s + Systematic.pre V r.val := by
    have h : 6*V.legalPeriod ≤ Eval.span s := by
      have : 6*V.legalPeriod ≤ Eval.unit V.s :=
        le_trans le_self_add (le_trans le_self_add (V.phase (paid (s:=s) i big)).1)
      exact this.trans (Nat.div_le_self _ _)
    change s.compute + (Eval.unit s + 6*V.legalPeriod) ≤ _
    unfold Wave.origin Systematic.pre
    split
    · omega
    next f =>
      have := Nat.le_mul_of_pos_left (Eval.span s) (show 0 < r.val by omega)
      omega
  have twice : 2 ≤ V.code := by
    have q := (stages s).1
    change 2 ≤ (305+42)*s.Q
    omega
  exact Nat.add_le_add base
    (twice.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos z.val)))

end Loading

end
end Gacs.Paper.Frontier.WorkBand
