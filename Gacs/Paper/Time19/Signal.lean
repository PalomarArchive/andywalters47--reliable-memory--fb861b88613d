module

public import Gacs.Paper.Time19.SourceGoal
public import Gacs.Paper.Time19.Visibility

/-! The finite prefix on which the selector actually runs gives
precisely the unmarked projected trigger on the original history. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} {p : Design} {n i j : ℕ} {x : ℤ} {a u v t : Time}
    {w w' : Sample p.base}

theorem delaySmall (f : Layout) (n : ℕ) :
    (delay f n:Time) ≤ 6*(upper f.R n:Time) := by
  cases n with
  | zero => simp [delay]
  | succ n =>
    have ht : 23*(upper f.R n:ℝ) ≤ upper f.R (n+1) := (Eleven.step f.large n).bigH
    rw [← NNReal.coe_le_coe, delay]
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) (upper f.R n)]

theorem delayPaid (f : Layout) (n : ℕ) :
    (delay f n:Time) ≤ 9*(upper f.R n:Time) :=
  (delaySmall f n).trans (mul_le_mul_of_nonneg_right (by norm_num) zero_le)

theorem triggerLater (eq : Lift21.agrees (area p.plan n x) i w w')
    (h : trigger p n x a w i) : trigger p n x a w' i := by
  obtain ⟨l,jump,armed,u,start,cut,enter⟩ := h
  have shell : Lift21.agrees (band p.plan n x) i w w' := by
    intro z atZ y inside
    have bnd : 23*B p.plan.R n ≤ B p.plan.R (n+1) := (Eleven.step p.plan.large n).bigW
    rw [band,Finset.mem_Icc] at inside
    exact eq _ atZ _ (Finset.mem_Icc.mpr (by constructor <;> omega))
  have early (r : Time) (within : r ≤ u) :
      watch p.qread (n+1) w x r = watch p.qread (n+1) w' x r := by
    refine visible p.qread (n+1) x r i w w' ?_ eq
    rw [delay,Nat.cast_mul,Nat.cast_ofNat]
    exact (add_le_add_left within _).trans cut
  have lower := visible p.qread n x l i w w' (by rw [jump,Nat.cast_add]; exact le_rfl) shell
  refine ⟨l,jump,?_,u,start,cut,?_⟩
  · unfold ready
    rw [←lower]
    exact armed
  unfold entered
  dsimp only
  rw [←early _ le_rfl,←early _ start,←early _ zero_le]
  exact enter

theorem signal :
    firing p n x a w i ↔ dated p.plan n a i ∧ trigger p n x a w i := by
  have h : Lift21.agrees (area p.plan n x) i (prefixAt (area p.plan n x) w i) w :=
    Lift21.agrees_extend _
  exact and_congr_right' ⟨triggerLater h,triggerLater h.flip⟩

variable {s : Level} {L A : Layer} (r : Reader s L A) (h : History ℤ L.S)

theorem seenBare (good : ¬marked s L h x t) (none : unobstructed r h x t) :
    bare r h x t = decoded r h x t := by
  rw [retain r h none,proposal,ite_eq_right good]
  rfl

theorem liveBare (on : A.L.present (decoded r h x t)) :
    bare r h x t = decoded r h x t :=
  seenBare r h (fun bad => on (A.L.holes ((marked_iff r h x t).mpr bad))) (alone r h on)

theorem presentRead (q : Scheme b) (n : ℕ) (w : Sample b)
    (on : (layer (scheme q) n).L.present (hist (scheme q) n w x t)) :
    watch q n w x t = hist (scheme q) n w x t := by
  cases n with
  | zero => rfl
  | succ n => exact liveBare (q.read n) _ on

theorem gateOn (on : (p.floor n).L.present (p.history n w x j)) :
    ready p n x w j ↔ gate p n x w j := by
  have same : watch p.qread n w x j = p.history n w x j :=
    presentRead p.qread n w on
  unfold ready gate
  rw [same]

theorem atReading (safe : protectedReads r h)
    (guard : Twenty.guarded r h x a false) (lo : a ≤ t) (hi : t ≤ a+2*s.next.high) :
    bare r h x t = decoded r h x t := by
  have ht : 0 < (Nineteen.lookback s:Time) := by
    have q : 0 < s.Q := by have := (stages s).1;omega
    have u := (scales_pos s.plan.large s.n).2.2
    unfold Nineteen.lookback
    positivity
  have b := read_prior r h safe guard lo hi t le_rfl (lt_add_of_pos_right _ ht)
  exact seenBare r h b.1 b.2

end
end Gacs.Paper.Frontier.Time19
