module

public import Gacs.Paper.Lift21.Seed
public import Gacs.Paper.S14.Sprouting

/-! C ← D. Recover the bounded sequence of visits in 21.11 from individual 21.10 moves using the actual G-size field of each visited letter. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Orbit b) (n : ℕ) (x : ℤ)

abbrev Fields := (layer u n).S → Fourteen.Sprout ⟨b.plan,n⟩
structure Visit where
  site : ℤ
  date : Time

variable (F : Fields u n) (w : Sample b)
def letter (z : Visit) := F (hist u n w z.site z.date)
def lengthAt (z : Visit) := (letter u n F w z).size.val
def live (z : Visit) :=
  (layer u n).L.present (hist u n w z.site z.date) ∧
    (letter u n F w z).kind = .germ ∧ 0 < lengthAt u n F w z

/-- The horizon H in (21.12) uses the reported size at this visit. -/
def attempt (z : Visit) : Time :=
  15 * Twelve.tau Twelve.p₂ (upper b.plan.R n) * b.plan.R * lengthAt u n F w z

/-- The projected field itself puts a cap on the trajectory.
This says nothing about how that field is maintained. -/
theorem field_cap (z : Visit) : lengthAt u n F w z ≤ 5*Q b.plan.R n :=
  Nat.le_of_lt_succ (letter u n F w z).size.isLt

def openAt (f : Layout) (n i : ℕ) : Time :=
  start f n + upper f.R (n+1) + (i:Time)*duration f n

/-- Every requested attempt fits into the two upper periods,
even if the first upper period was spent obtaining a usable head. -/
theorem fits_time {i : Fin (rounds b.plan n)} {z : Visit}
    (h : z.date ≤ openAt b.plan n i.val) :
    z.date + attempt u n F w z ≤ openAt b.plan n (i.val+1) ∧
      z.date + attempt u n F w z ≤ byFinish b.plan n := by
  have l : z.date + attempt u n F w z ≤ openAt b.plan n (i.val+1) := by
    have a : attempt u n F w z ≤ duration b.plan n :=
      attempt_time b.plan n (field_cap u n F w z)
    rw [openAt,Nat.cast_add,Nat.cast_one,add_mul,one_mul,←add_assoc]
    exact add_le_add h a
  have p := (Nat.mul_le_mul_right (duration b.plan n)
    (show i.val+1 ≤ rounds b.plan n from i.isLt)).trans (room b.plan n)
  refine ⟨l,l.trans ?_⟩
  rw [openAt,byFinish,two_mul,←add_assoc]
  exact add_le_add_right (by exact_mod_cast p) _

def realStep {N : ℕ} {H : Set (Sample b)} (p : Schedule b n (zone b.plan n x) N H)
    (i : Fin N) (z z' : Visit) :=
  z'.date ≤ z.date + attempt u n F w z ∧
  lengthAt u n F w z ≤ lengthAt u n F w z' ∧
    (5 * lengthAt u n F w z ≤ 4 * lengthAt u n F w z' ∨ adverseAt n m u x p w i)

/-- What remains of 21.9–11 on paths where no upper body has
appeared. The tag is the proof invariant selecting the visits
being followed. It is not an extra field of the local rule.
Only the stopped requests may be used to pay for a failed advance. -/
structure Pursuit (H : Set (Sample b))
    (p : Schedule b n (zone b.plan n x) (rounds b.plan n) H) where
  tag : Sample b → ℕ → Visit → Prop
  initial : ∀ v ∈ H, (∃ y, seed m u n x v y) →
    ∃ z, tag v 0 z ∧ z.date ≤ openAt b.plan n 0
  real : ∀ v ∈ H, ∀ i z, tag v i z → live u n F v z
  forward : ∀ v ∈ H, ∀ (i : Fin (rounds b.plan n)) z,
    tag v i.val z → z.date + attempt u n F v z ≤ byFinish b.plan n →
    ∃ z', tag v (i.val+1) z' ∧ z.date ≤ z'.date ∧
      realStep m u n x F v p i z z'

variable {H : Set (Sample b)} {p : Schedule b n (zone b.plan n x) (rounds b.plan n) H}
    (a : Pursuit m u n x F H p)

include a in
/-- The first step, field cap, and 21.10 single-step alternative
iterate into exactly the deterministic series paid by 21.11. -/
theorem pursued (e : LocalInput m u n x w) (o : w ∈ H) :
    series m u n p.draws w := by
  let N := rounds b.plan n
  let T (i : Fin (N+1)) := {z : Visit // a.tag w i.val z ∧ z.date ≤ openAt b.plan n i.val}
  obtain ⟨z,v,h⟩ := a.initial w o (seeded m u n x e)
  let first : T 0 := ⟨z,v,h⟩
  have step (i : Fin N) (q : T i.castSucc) :
      ∃ y : T i.succ, realStep m u n x F w p i q.val y.val := by
    obtain ⟨r,d⟩ := fits_time u n F w (i := i) q.property.2
    obtain ⟨z',tag,_,k⟩ := a.forward w o i q.val q.property.1 d
    exact ⟨⟨z',tag,k.1.trans r⟩,k⟩
  choose next ok using step
  let path := Fin.induction (motive := T) first next
  let L (i : Fin (N+1)) := lengthAt u n F w (path i).val
  have moves (i : Fin N) :
      realStep m u n x F w p i (path i.castSucc).val (path i.succ).val := by
    unfold path
    rw [Fin.induction_succ]
    exact ok i _
  refine ⟨L,fun i => (a.real w o _ _ (path i).property.1).2.2,fun i =>
    (moves i).2.1,field_cap _ _ _ _ _,?_⟩
  intro i
  exact (moves i).2.2.imp_right (paid_read n m u x p o e)

end
end Gacs.Paper.Lift21
