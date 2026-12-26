module

public import Gacs.Paper.Gap15.ClockBalance

/-! G · §16.4 → §20.2. To read a clock on the old side of a split, restrict the traceback to dates that could not have reached this age since the start. One quarter of a lower dwell per lost age is already guaranteed at every actual read. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


/-- At the last age a marked member may have to clear its mark before
crossing. Its inhibited timer may return to 65 on that call. -/
def cutCalls (x : Cell s) (n : ℕ) :=
  if n ≠ 0 ∧ x.age.val = s.U-1 ∧ x.doomed = true then max n 65 + 1 else n

@[simp] theorem cutCalls_zero (x : Cell s) : cutCalls x 0 = 0 := by
  simp only [cutCalls,ne_eq,not_true_eq_false,false_and,ite_false]

theorem cutCalls_floor (x : Cell s) (n : ℕ) : n ≤ cutCalls x n := by
  unfold cutCalls
  split <;> omega

theorem cutCalls_cap (x : Cell s) (p : n ≤ m) (q : 65 ≤ m) : cutCalls x n ≤ m+1 := by
  unfold cutCalls
  split <;> omega

theorem cutCalls_young (x : Cell s) (p : x.age.val < s.U-1) (n : ℕ) : cutCalls x n = n := by
  unfold cutCalls
  rw [ite_eq_right (fun f => p.ne f.2.1)]

def splitReserve (s : Level) (a d n : ℕ) :=
  (s.U-a)*134 + (2*s.Q-d)*67 + n

def splitBalance (r : Reader s L U) (h : History ℤ L.S) (endAt : Time) (i : Event) (n : ℕ) :=
  i.t + (splitReserve s (age r h i 0) (radius r h i) (cutCalls (headAt r h i) n):Time)*s.high ≤ endAt

namespace splitBalance

theorem move (paid : splitBalance r h b i n) (lag : j.t ≤ i.t+s.high)
    (step : splitReserve s (age r h j 0) (radius r h j) (cutCalls (headAt r h j) m) + 1 ≤
            splitReserve s (age r h i 0) (radius r h i) (cutCalls (headAt r h i) n)) :
    splitBalance r h b j m := by
  have p := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr step) (zero_le : (0:Time) ≤ s.high)
  rw [Nat.cast_succ,add_mul,one_mul,add_comm] at p
  exact ((add_le_add_left lag _).trans (by
    rw [add_assoc]
    exact add_le_add_right p _)).trans paid

theorem at_read (paid : splitBalance r h b i n)
    (lag : j.t ≤ i.t+s.high) (live : 1 ≤ n)
    (same : age r h i 0 = age r h j 0) (fixed : radius r h i = radius r h j) :
    splitBalance r h b j 0 := by
  have := cutCalls_floor (headAt r h i) n
  apply paid.move lag
  rw [same,fixed,cutCalls_zero]
  unfold splitReserve
  omega

theorem count (paid : splitBalance r h b i n) (lag : j.t ≤ i.t+s.high)
    (same : age r h j 0 = age r h i 0) (fixed : radius r h j = radius r h i)
    (tick : cutCalls (headAt r h j) m+1 ≤ cutCalls (headAt r h i) n) :
    splitBalance r h b j m := by
  apply paid.move lag
  rw [same,fixed]
  unfold splitReserve
  omega

theorem tick (paid : splitBalance r h b i n) (lag : j.t ≤ i.t+s.high) (live : 1 ≤ n)
    (more : age r h i 0+1 = age r h j 0) (fixed : radius r h j = radius r h i)
    (loaded : m ≤ p₁) : splitBalance r h b j m := by
  have young : age r h j 0 < s.U := by simp only [age,zero_mul,add_zero]; exact Fin.isLt _
  change m ≤ 132 at loaded
  have := cutCalls_cap (headAt r h j) loaded (by decide)
  have := cutCalls_floor (headAt r h i) n
  apply paid.move lag
  rw [fixed]
  unfold splitReserve
  omega

theorem blocked (paid : splitBalance r h b i 0) (lag : j.t ≤ i.t+s.high)
    (link : DelayLink r h i j 0 0)
    (inside : radius r h j < 2*s.Q)
    (short : m ≤ Seventeen.pause) : splitBalance r h b j m := by
  apply paid.move lag
  have young : age r h j 0 < s.U := by simp only [age,zero_mul,add_zero]; exact Fin.isLt _
  change m ≤ 65 at short
  have := cutCalls_cap (headAt r h j) short le_rfl
  unfold splitReserve
  rcases link.2 with ⟨e,h⟩|⟨e,h⟩ <;> omega

end splitBalance

/-- This predicate is closed backwards under one upward age
write and one full read lag. It never admits age zero. -/
def priorPhase (s : Level) (a v : Time) (k : ℕ) :=
  v+s.low/4 ≤ a+(k:Time)*(s.low/4)

theorem priorPhase.move (h : priorPhase s a v k) (lag : u+s.low/4 ≤ v)
    (age : k ≤ n+1) : priorPhase s a u n := by
  have side := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr age) (zero_le : (0:Time) ≤ s.low/4)
  rw [Nat.cast_succ,add_mul,one_mul] at side
  have early := (add_le_add_left lag (s.low/4)).trans (h.trans (add_le_add_right side _))
  rw [← add_assoc a] at early
  exact le_of_add_le_add_right early

theorem priorPhase.prev (h : priorPhase s a v k) (lag : u ≤ v)
    (same : k = n) : priorPhase s a u n := by
  subst n
  exact (add_le_add_left lag _).trans h

theorem priorPhase.positive (h : priorPhase s a v k) (lo : a ≤ v) : 0 < k := by
  by_contra! bad
  have pos : 0 < s.low := (limits s).2.2.1
  unfold priorPhase at h
  rw [Nat.eq_zero_of_le_zero bad,Nat.cast_zero,zero_mul,add_zero] at h
  exact (lt_add_of_pos_right v (by positivity : 0 < s.low/4)).not_ge (h.trans lo)

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)
variable {o : ℤ}

/-- Extension clocks can only block preterminal calls. At the
terminal age only member clocks enter the safe-cut predicate. -/
def priorCell (o : ℤ) (a : Time) (q : Event) :=
  resident j.r j.h o q ∧
    calm (headAt j.r j.h q) ∧
    priorPhase j.s a q.t (age j.r j.h q 0)

theorem prior_age (h : j.priorCell o a ⟨x,v⟩) (lo : a ≤ v) :
    0 < (headAt j.r j.h ⟨x,v⟩).age.val := by
  simpa only [age,zero_mul,add_zero] using h.2.2.positive lo

end Stage

end
end Gacs.Paper.Frontier
