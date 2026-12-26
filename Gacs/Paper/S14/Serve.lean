module

public import Gacs.Paper.S14.Cost

/-! Actual service of the delayed subrules in Lemma
14.7. Allow an initial partial dwell and arbitrary
initial countdown. The rule must act on each clean
observation until its assignment is done. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob)

variable {S D : Type} {M : Rob S D} {h : History ℤ S} {x : ℤ} {a t : Time}

structure IntervalChecks (M : Rob S D) (h : History ℤ S) (x : ℤ) (a t : Time) : Prop where
  passed : Fourteen.passed M h
  regular : rightConstant h
  finite : finiteSwitches h
  occupied : ∀ b, a ≤ b → b ≤ t → M.L.present (h x b)
  checks : ∀ b, a ≤ b → b ≤ t → guard M h x b true

variable (run : IntervalChecks M h x a t)

/-- One full upper period into a continuously
occupied interval, each switch uses a read in that
interval with a predecessor no more than one upper
period earlier. -/
theorem recent_switch {v : Time} (low : a+M.P.upper ≤ v) (high : v ≤ t)
    (sw : switch h x v) (z : IntervalChecks M h x a t) :
    ∃ w, a ≤ w ∧ w < v ∧ v ≤ w+M.P.upper ∧ switch h x w ∧
      ∃ d, w < d ∧ d ≤ v ∧ h x d = h x w ∧
        Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h d) x) (h x v) := by
  have pos := M.P.pos.trans_le M.P.ordered
  have av := (lt_add_of_pos_right _ pos).trans_le low
  obtain ⟨w,c,i,_⟩ := prior z.finite (zero_le.trans_lt av) sw
  have g := z.checks _ av.le high
  have e : M.L.present (h x w) := by
    rcases le_total a w with l|l
    · exact z.occupied _ l (i.1.le.trans high)
    · rw [← throughout z.regular i l av]
      exact z.occupied _ le_rfl (av.le.trans high)
  have l := upper z.passed i e (arm_self _ g) z.regular
  obtain ⟨u,m,n,_,d,q⟩ := observation z.passed z.regular z.finite c i e g
  exact ⟨w,le_of_add_le_add_right (low.trans l),i.1,l,c,u,m,le_self_add.trans n,d,q⟩

def acts (M : Rob S D) (h : History ℤ S) (x : ℤ) (a t : Time) (work : S → ℕ) :=
  ∀ b z, a ≤ b → b ≤ t →
    Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h b) x) z →
    work z = 0 ∨ work z < work (h x b)

variable {work : S → ℕ} {N : ℕ}

include run

/-- After n full upper periods the n required
actions have taken effect at every qualifying switch.
A done state cannot be undone under the acts condition. -/
theorem completed_by (size : ∀ z, work z ≤ N) (act : acts M h x a t work)
    (n : ℕ) (v : Time) (low : a+(n:Time)*M.P.upper ≤ v)
    (high : v ≤ t) (sw : switch h x v) :
    work (h x v) ≤ N-n := by
  induction n generalizing v with
  | zero => exact size _
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc] at low
    obtain ⟨w,l,m,d,b,u,i,j,k,y⟩ :=
      recent_switch ((add_le_add_left le_self_add _).trans low) high sw run
    have q := ih w (le_of_add_le_add_right (low.trans d)) (m.le.trans high) b
    have e := act _ _ (l.trans i.le) (j.trans high) y
    rw [k] at e
    omega

/-- N+1 upper periods suffice at an arbitrary
observation date. The extra one accounts for the age
of the currently displayed value. -/
theorem ready (size : ∀ z, work z ≤ N) (act : acts M h x a t work)
    (time : a+tau N M.P.upper ≤ t) : work (h x t) = 0 := by
  rw [tau,add_mul,one_mul,← add_assoc] at time
  have at' : a+M.P.upper ≤ t := (add_le_add_left le_self_add _).trans time
  have p : up M h x t := fun u l m => run.occupied u
    (le_of_add_le_add_right (at'.trans m)) l
  have g : observed M h x t := fun v l m => run.checks v
    (le_of_add_le_add_right (at'.trans m.le)) l
  obtain ⟨v,vle,l,f⟩ := last_switch run.passed p g (le_add_self.trans at')
  obtain ⟨w,k,i,h',m⟩ := latest run.regular run.finite x t
  have y := l.trans_le (add_le_add_left (m v vle f) _)
  rw [h']
  simpa using completed_by run size act N w (le_of_add_le_add_right (time.trans y.le)) k i

/-- The same condition on the values which are really written. -/
def pays (M : Rob S D) (h : History ℤ S) (x : ℤ) (a t : Time) (work : S → ℕ) :=
  ∀ b v, a ≤ b → b ≤ v → v ≤ t →
    Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h b) x) (h x v) →
    work (h x v) = 0 ∨ work (h x v) < work (h x b)

theorem paid_by (size : ∀ z, work z ≤ N) (act : pays M h x a t work)
    (n : ℕ) (v : Time) (low : a+(n:Time)*M.P.upper ≤ v)
    (high : v ≤ t) (sw : switch h x v) :
    work (h x v) ≤ N-n := by
  induction n generalizing v with
  | zero => exact size _
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc] at low
    obtain ⟨w,l,m,d,b,u,i,j,k,y⟩ :=
      recent_switch ((add_le_add_left le_self_add _).trans low) high sw run
    have q := ih w (le_of_add_le_add_right (low.trans d)) (m.le.trans high) b
    have e := act _ _ (l.trans i.le) j high y
    rw [k] at e
    omega

theorem paid_ready (size : ∀ z, work z ≤ N) (act : pays M h x a t work)
    (time : a+tau N M.P.upper ≤ t) : work (h x t) = 0 := by
  rw [tau,add_mul,one_mul,← add_assoc] at time
  have at' : a+M.P.upper ≤ t := (add_le_add_left le_self_add _).trans time
  have p : up M h x t := fun u l m => run.occupied u
    (le_of_add_le_add_right (at'.trans m)) l
  have g : observed M h x t := fun v l m => run.checks v
    (le_of_add_le_add_right (at'.trans m.le)) l
  obtain ⟨v,vle,l,f⟩ := last_switch run.passed p g (le_add_self.trans at')
  obtain ⟨w,k,i,h',m⟩ := latest run.regular run.finite x t
  have y := l.trans_le (add_le_add_left (m v vle f) _)
  rw [h']
  simpa using paid_by run size act N w (le_of_add_le_add_right (time.trans y.le)) k i

/-- From a switch on, the n required actions have taken effect at every
switch which comes after more than n-1 upper periods. -/
theorem completed_from (size : ∀ z, work z ≤ N) (act : acts M h x a t work) (first : switch h x a)
    (n : ℕ) (v : Time) (from₀ : a ≤ v) (low : a+(n:Time)*M.P.upper < v+M.P.upper)
    (high : v ≤ t) (sw : switch h x v) :
    work (h x v) ≤ N-n := by
  have pos := M.P.pos.trans_le M.P.ordered
  induction n generalizing v with
  | zero => exact size _
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc] at low
    have low' := lt_of_add_lt_add_right low
    have av : a < v := le_self_add.trans_lt low'
    obtain ⟨w,c,i,late⟩ := prior run.finite (zero_le.trans_lt av) sw
    have aw := late a av first
    have g := run.checks _ from₀ high
    have e := run.occupied _ aw (i.1.le.trans high)
    have l := upper run.passed i e (arm_self _ g) run.regular
    obtain ⟨u,m,d,_,k,y⟩ := observation run.passed run.regular run.finite c i e g
    have q := ih w aw (low'.trans_le l) (i.1.le.trans high) c
    have uv := le_self_add.trans d
    have r := act _ _ (aw.trans m.le) (uv.trans high) y
    rw [k] at r
    omega

/-- N upper periods suffice at an arbitrary date, when the count starts
at a switch. -/
theorem ready_from (size : ∀ z, work z ≤ N) (act : acts M h x a t work) (first : switch h x a)
    (time : a+(N:Time)*M.P.upper ≤ t) : work (h x t) = 0 := by
  have pos := M.P.pos.trans_le M.P.ordered
  have at₀ : a ≤ t := le_self_add.trans time
  obtain ⟨w,k,i,h',m⟩ := latest run.regular run.finite x t
  have aw := m a at₀ first
  rw [h']
  rcases le_or_gt (a+M.P.upper) t with far|near
  · have p : up M h x t := fun u l m => run.occupied u
      (le_of_add_le_add_right (far.trans m)) l
    have g : observed M h x t := fun v l m => run.checks v
      (le_of_add_le_add_right (far.trans m.le)) l
    obtain ⟨v,vle,l,f⟩ := last_switch run.passed p g (le_add_self.trans far)
    have y := l.trans_le (add_le_add_left (m v vle f) _)
    simpa using completed_from run size act first N w aw (time.trans_lt y) k i
  · simpa using completed_from run size act first N w aw
      (time.trans_lt (near.trans_le (add_le_add_left aw _))) k i

end
end Gacs.Paper.Fourteen
