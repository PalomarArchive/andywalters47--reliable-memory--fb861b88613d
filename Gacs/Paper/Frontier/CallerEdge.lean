module

public import Gacs.Paper.Frontier.CallerDuplicate

/-! §16.4 → §19.12. The actual protected Finish interval supplies the cold calls. The large drift envelope alone does not guarantee that an old pitch is past Growing. It does exclude precisely Compute. March continuity then preserves the sharper two intervals. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}


open Fourteen Stage
open Live.Parity
set_option exponentiation.threshold 6000 in
set_option maxRecDepth 3500 in
theorem awayCompute (s : Level) (room : Lift21.wideEnough ≤ s.plan.R)
    {z : Age s} (h : edgeAge (newRange s-2) z) : z.val ≠ s.compute := by
  have high : 10^16 ≤ s.plan.R := (by decide : 10^16 ≤ Lift21.wideEnough).trans room
  have pay := Nat.mul_le_mul_right s.Q high
  have k := s.plan.positive
  have l : 0 < s.next.P := (Eleven.lengths s.plan (s.n+1)).2.2.1
  have q := (stages s).1
  have left : s.plan.R*s.Q ≤ s.compute := by
    apply Nat.mul_le_mul_right
    exact (Nat.le_mul_of_pos_left _ k).trans (Nat.le_mul_of_pos_right _ l)
  have right : s.compute+s.plan.R*s.Q ≤ s.U := by
    have f : s.process < s.U := by have := stages s;omega
    exact (Nat.add_le_add_left left _).trans f.le
  unfold edgeAge newRange at h
  norm_num at pay
  omega

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable {o : ℤ} {u b t : Time} {k i : ℕ}

theorem lateStart (fs : j.FinishSpan o u b k) (on : i < j.s.Q) :
    j.s.growing ≤ (stateRow j.r j.h o b i).age.val := by
  have l := fs.old on
  unfold Level.U Level.stop at l
  omega

theorem cold (fs : j.FinishSpan o u b k) (on : i < j.s.Q)
    (l : b ≤ t) (d : t ≤ splitEnd j.s b) :
    (j.cell (j.h (Nineteen.place j.s o i) t)).2.core.val.frozen.val = 0 := by
  have h := fs.intact
  have z : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have e : nearEnd j.s u + 2817*j.s.high < t :=
    lt_of_lt_of_le (add_lt_add_right
      (mul_lt_mul_of_pos_right (by norm_num : (2817:Time) < 2820) z) _) (fs.endAt.le.trans l)
  exact j.cohort_cold h.dry h.safe h.held e d (j.cohort_resident (fs.stays _ ⟨l,d⟩) on)

theorem idleAge (fs : j.FinishSpan o u b k) (on : i < j.s.Q)
    (l : b ≤ t) (d : t ≤ splitEnd j.s b) :
    Systematic.Rest.idleAge j.s (stateRow j.r j.h o t i).age.val := by
  let x := Nineteen.place j.s o i
  let P := fun z => Systematic.Rest.idleAge j.s (j.A.F z).age.val
  have run := fs.body on le_rfl l d
  by_contra bad
  obtain ⟨v,h,r,g,miss,seen⟩ := firstExit j.ground.regular.right j.ground.regular.finite
    (x:=x) (a:=b) (t:=t) (P:=P) l (.inr (lateStart a j fs on)) bad
  obtain ⟨w,sw,y,_⟩ := prior j.ground.regular.finite (zero_le.trans_lt h) g
  have e := max_lt h y.1
  have eq := throughout j.ground.regular.right y (le_max_right b w) e
  have same := seen _ (le_max_left b w) e
  have prev : max b w ∈ Set.Icc b t := ⟨le_max_left _ _,e.le.trans r⟩
  have last : v ∈ Set.Icc b t := ⟨h.le,r⟩
  have v₀ := run.active prev
  rw [eq] at v₀
  have gift := permitted j.ground.tests j.ground.regular.right j.ground.regular.finite sw y
    (j.ground.letters _ v₀).1 (arm_self j.M (run.tests v last))
  have call : Ten.allowed j.A.M.L j.A.M.Tr (j.A.h x (max b w)) (j.A.h x v) := by
    rw [eq]; exact prior_legal j.ground.regular.right y gift
  obtain ⟨_,_,q⟩ := j.side call
  let f := fun v => (j.A.F (j.A.h x v)).age.val
  have moves : (f v = f (max b w) ∨ f v = f (max b w)+1) ∨
      (f (max b w) = j.s.U-1 ∧ f v = 0) :=
    motion q (run.live _ prev) (run.live _ last) (cold a j fs on prev.1 (prev.2.trans d))
  have off : f v ≠ j.s.compute :=
    awayCompute j.s fs.room (fs.edge on h.le (r.trans d))
  change ¬(f v < j.s.compute ∨ j.s.growing ≤ f v) at miss
  change f (max b w) < j.s.compute ∨ j.s.growing ≤ f (max b w) at same
  have q' := stages j.s
  omega


end
end Gacs.Paper.Frontier.Caller

