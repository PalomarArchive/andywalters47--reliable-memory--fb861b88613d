module

public import Gacs.Paper.Uniform.LiveCmdTick

/-! §19.6. Reserve one physical call for the last digit,
Q for the suffix and Q for the outward echo. This fits in
the third capture even when the quotient leaves spare ages.
No adjacency phase is assumed at a final closing call. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Thirteen Seventeen Template Frontier Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x : ℤ} {root : Turn.seat s.next x = 0} {y : Triple s}


def suffixAt (s : Level) := gather s 2 + 1
def echoAt (s : Level) := suffixAt s + s.Q
def arrivedAt (s : Level) := echoAt s + s.Q

theorem gatherEnd (s : Level) (r : Fin 3) : gather s r ≤ gather s 2 := by
  have h : r.val * Eval.span s ≤ 2 * Eval.span s :=
    Nat.mul_le_mul_right _ (show r.val ≤ 2 by omega)
  have e : (2:Fin 3).val = 2 := rfl
  unfold gather origin
  rw [e]
  omega

theorem arrivalSpace (s : Level) (b : 6*s.Q ≤ Eval.unit s) :
    arrivedAt s + 1 < nextRound s 2 := by
  have d := (stages s).1
  have g : 4*Eval.unit s ≤ Eval.span s := by unfold Eval.unit; omega
  unfold arrivedAt echoAt suffixAt gather nextRound
  omega

theorem finalReach (s : Level) : reachable s (finalBound s) := by
  unfold reachable finalBound
  omega

theorem commandSpace (b : Funded v (task y)) :
    mouth s.next + Store.wide s.next ≤ s.next.Q := by
  have h := b.narrow
  change Binary.width s.next.next + utility s.next.next + (3+Store.wide s.next) < s.next.Q at h
  unfold mouth payloadStart
  omega

theorem commandSite (b : Funded v (task y)) {i : ℤ}
    (r : (mouth s.next:ℤ) ≤ i ∧ i < (mouth s.next + Store.wide s.next:ℕ)) :
    inside s.next i := by
  have k := commandSpace b
  unfold inside
  omega

theorem slotRange (s : Level) {j : ℕ} (h : j < Store.wide s) :
    (mouth s:ℤ) ≤ mouth s+(j:ℤ) ∧ (mouth s:ℤ)+j < (mouth s + Store.wide s:ℕ) := by
  omega

/-- Round `r` at site `i` gathers until this call and then echoes. -/
def gatherStop (s : Level) (r : Fin 3) (i : ℤ) :=
  date s i (origin s r + 3*Eval.unit s + 4*s.Q + 2*i.toNat)
/-- From this call every site of the row echoes. -/
def echoFrom (s : Level) (r : Fin 3) := 132*(origin s r + 3*Eval.unit s + 6*s.Q) + 65*s.Q
/-- From this call no site of the row writes bank `r` in this round. -/
def restFrom (s : Level) (r : Fin 3) := 132*(origin s r + 3*Eval.unit s + 14*s.Q) + 65*s.Q

theorem roomy (b : Funded v (task y)) :
    86*s.next.Q + 2 ≤ Eval.unit s.next ∧ 4*Eval.unit s.next ≤ Eval.span s.next := by
  have q := b.quarter.2
  change 2 + 2*((p.setup+42)*s.next.Q) + 2*s.next.Q ≤ Eval.unit s.next at q
  have w : 42*s.next.Q ≤ (p.setup+42)*s.next.Q :=
    Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  refine ⟨by omega,?_⟩
  unfold Eval.unit
  omega

theorem mouthSite (b : Funded v (task y)) : inside s.next (mouth s.next) := by
  have k := commandSpace b
  have w := windowSize s.next
  unfold inside
  omega

namespace Colonies
variable (h : Colonies v d)
include h

theorem lasts :
    d.intact v (finalBound s.next) :=
  h.intact ((through _ le_rfl).le.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))

theorem captures (root : Turn.seat s.next x = 0) (b : Funded v (task y))
    {i : ℤ} (a : inside s.next i) {t : ℕ}
    (lo : gather s.next 2 ≤ t) (hi : t < arrivedAt s.next) :
    openAt (d.trace v y root) 2 t i := by
  let w := d.trace v y root
  have c := d.kept v y root (finalReach _) h.lasts
  have e := arrivalSpace _ b.quarter.1
  change arrivedAt s.next+1 < nextRound s.next 2 at e
  have f := horizon s.next 2
  have k : t < finalBound s.next := by unfold finalBound; omega
  have n : count s.next i t < origin s.next 2 + Eval.span s.next := by
    unfold nextRound at e
    unfold count
    omega
  exact (stop _ _ _ (w.level t i a) (c.age t k i a (by change 65*s.next.Q ≤ t;unfold gather at lo;omega)) a lo n).1

/-- One call of bank `r` on the clean row, in terms of the wave count. -/
theorem bankNext (root : Turn.seat s.next x = 0) (b : Funded v (task y)) (r : Fin 3)
    {i : ℤ} (a : inside s.next i) {t : ℕ} (warm : 65*s.next.Q ≤ t)
    (hi : t < finalBound s.next)
    (early : r = 2 → count s.next i t + 1 ≠ s.next.process) :
    RoundCast.bank r (d.ballot v x (t+1) i) =
      castAt v d x y root r t i (count s.next i t) := by
  have c := d.kept v y root (finalReach _) h.lasts
  have age : Eval.age (d.site v x t i).blur = count s.next i t := c.age t hi i a warm
  have st := Seed.roundStep (root := root) (h.lasts _ hi) b a r (by rw [age]; exact early)
  rw [age] at st
  exact st

end Colonies

end
end Gacs.Paper.Uniform.Live.Desk.Wave

