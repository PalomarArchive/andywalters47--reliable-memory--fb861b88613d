module

public import Gacs.Paper.Time19.Marks
public import Gacs.Paper.Time19.Bare

/-! The original lower history, including marks and conflict filtering,
fits inside the delay. No regularity or execution assumption is made. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} (q : Scheme b) {n : ℕ} {w v : Sample b}
    {x y : ℤ} {t d : Time}

def Through (q : Scheme b) (n : ℕ) : Prop :=
  ∀ (x : ℤ) (t d : Time) (w v : Sample b),
    t+6*(upper b.plan.R n:Time) ≤ d →
    Lift21.agrees (band b.plan n x) d w v →
    hist (scheme q) n w x t = hist (scheme q) n v x t

theorem lowerSame (prev : Through q n)
    (bound : t+9*(upper b.plan.R n:Time) ≤ d)
    (eq : Lift21.agrees (band b.plan (n+1) x) d w v)
    (near : |y-x| ≤ (B b.plan.R (n+1):ℤ)) :
    Same (L:=layer (scheme q) n) (atLevel b n)
      (hist (scheme q) n w) (hist (scheme q) n v) y t := by
  intro z p u l
  change u ≤ t+3*(upper b.plan.R n:Time) at l
  apply prev z u d w v (by rify at l bound ⊢; linarith only [l,bound])
  intro i h a g
  have space : 23*B b.plan.R n ≤ B b.plan.R (n+1) := (Eleven.step b.plan.large n).bigW
  rw [band, Finset.mem_Icc] at g
  rw [abs_le] at near
  change z ∈ Ten.I (B b.plan.R (n+1)) y false at p
  simp only [Ten.in_I,Bool.false_eq_true,ite_false] at p
  exact eq i h a (Finset.mem_Icc.mpr (by constructor <;> omega))

theorem proposeSame (prev : Through q n)
    (bound : t+6*(upper b.plan.R (n+1):Time) ≤ d)
    (eq : Lift21.agrees (band b.plan (n+1) x) d w v)
    (near : |y-x| ≤ (B b.plan.R (n+1):ℤ)) :
    proposal (q.read n) (hist (scheme q) n w) y t =
      proposal (q.read n) (hist (scheme q) n v) y t := by
  have smaller : t+9*(upper b.plan.R n:Time) ≤ d := by
    have ht : 23*(upper b.plan.R n:ℝ) ≤ upper b.plan.R (n+1) := (Eleven.step b.plan.large n).bigH
    rw [← NNReal.coe_le_coe] at bound ⊢
    push_cast at bound ⊢
    linarith [Nat.cast_nonneg (α:=ℝ) (upper b.plan.R n)]
  have c := lowerSame q prev smaller eq near
  have car := seenScars (n+1) w v bound eq near
  rw [← atMark q w,← atMark q v] at car
  unfold proposal
  by_cases z : marked (atLevel b n) (floorAt q.levels n) (hist (scheme q) n w) y t
  · have z' : marked (atLevel b n) (floorAt q.levels n) (hist (scheme q) n v) y t := car.mp z
    rw [ite_eq_left z,ite_eq_left z']
  have z' : ¬marked (atLevel b n) (floorAt q.levels n) (hist (scheme q) n v) y t := mt car.mpr z
  rw [ite_eq_right z,ite_eq_right z']
  exact c.bareAt (q.read n)

theorem filterSame {S : Type} (vac : Vacancy S) {a a' : Config ℤ S} (B : ℕ)
    (eq : ∀ y, |y-x| ≤ (B:ℤ) → a y = a' y) :
    filterConflicts vac B a x = filterConflicts vac B a' x := by
  have same : conflict vac B a x ↔ conflict vac B a' x := by
    constructor
    · rintro ⟨z,ne,d,p⟩
      exact ⟨z,ne,d,eq z d.le ▸ p⟩
    rintro ⟨z,ne,d,p⟩
    exact ⟨z,ne,d,(eq z d.le).symm ▸ p⟩
  unfold filterConflicts
  rw [same,eq x (by simp)]

theorem exactRead : Exact := by
  intro b q n
  change Through q n
  induction n with
  | zero =>
    intro x t d w v bound eq
    exact floorZero w v (le_self_add.trans bound) eq
  | succ n ih =>
    intro x t d w v bound eq
    apply filterSame _ (B b.plan.R (n+1))
    intro y near
    exact proposeSame q ih bound eq near

theorem visible : Visibility := by
  intro b q n x t d w v bound eq
  cases n with
  | zero =>
    exact floorZero w v (le_self_add.trans bound) eq
  | succ n =>
    rw [delay,Nat.cast_mul,Nat.cast_ofNat] at bound
    have prev : Through q n := exactRead q n
    exact (lowerSame q prev bound eq (y:=x) (by simp)).bareAt (q.read n)

end
end Gacs.Paper.Frontier.Time19
