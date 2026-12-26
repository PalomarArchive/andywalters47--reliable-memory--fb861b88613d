module

public import Gacs.Paper.Gap15.Write

/-! G → 15.16. Stop a foreign extension remapping its address at Finish during the measured sweep. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

def splitYears : ℕ := 6*splitCharge
def byTime (s : Level) (a t : Time) (m : ℕ) := t ≤ a+(m:Time)*(s.low/4)

variable {s : Level} {S D : Type} {A : Scene s S D}
    {G : OpenGap} {a b t u : Time} {x : ℤ} {m : ℕ}

/-- The time window charged to a split is contained in six
quarter-lower periods for each upper period. -/
theorem within_split (d : b ≤ a+splitDuration s) : byTime s a b splitYears := by
  have f := (limits s).2.2.2.2
  refine d.trans (add_le_add_right ?_ _)
  unfold splitDuration splitYears
  push_cast
  convert mul_le_mul_of_nonneg_left f (zero_le : (0:Time) ≤ splitCharge/2) using 1 <;> ring

/-- Taking a genuine earlier read consumes one unit of the
quarter-period allowance, at an arbitrary simulated level. -/
theorem byTime.spend (h : byTime s a t (m+1)) (v : u+s.low/4 ≤ t) :
    byTime s a u m := by
  unfold byTime at *
  rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at h
  exact le_of_add_le_add_right (v.trans h)

namespace Sweep
variable (q : Sweep A G a b)

include q in
/-- At the initial instant there is no live swept point that
has already passed its recorded death. -/
theorem empty (l : mesh s G x) (e : q.date x ≤ t) (f : byTime s a t 0)
    (live : (atCell A ⟨x,t⟩).kind.live) : False := by
  have d := q.stamp x l
  have k : t ≤ a := by simpa [byTime] using f
  exact d.2.2.2 (by rwa [le_antisymm e (k.trans d.1)])

/-- Every extension present after its recorded death is young
enough for the earlier growth cutoff plus the actual elapsed
time. No assumption on its former origin is needed. -/
theorem outside (f : Table A) (l : mesh s G x) (e : q.date x ≤ t) (u : t ≤ b)
    (d : byTime s a t m) (live : (atCell A ⟨x,t⟩).kind.live)
    (z : extensionKind (atCell A ⟨x,t⟩).kind) :
    (ageAt A ⟨x,t⟩).val ≤ stopAt s+m := by
  induction m generalizing t with
  | zero => exact False.elim (q.empty l e d live)
  | succ m ih =>
    obtain ⟨v,t₀,i,g⟩ := q.read l e u live
    by_cases a₀ : (atCell A ⟨x,v⟩).kind.live
    · have act := Table.vertical g a₀ live
      rcases f.switch _ _ act with h|h
      · have h' : (atCell A ⟨x,v⟩).kind = (atCell A ⟨x,t⟩).kind := h.1
        rw [← h'] at z
        have nm : (A.F (A.h x v)).kind ≠ .member := by
          rintro w
          change extensionKind (A.F (A.h x v)).kind at z
          rw [w] at z
          rcases z with ⟨_,y|y⟩ <;> contradiction
        have r := ih t₀.le (le_self_add.trans (i.trans u)) (d.spend i) a₀ z
        have y : (ageAt A ⟨x,t⟩).val ≤ (ageAt A ⟨x,v⟩).val+1 := f.unit act nm
        omega
      have z₀ : (ageAt A ⟨x,t⟩).val = 0 := (finish_survives h live).2.1
      omega
    exact (f.early g a₀ live z).trans (Nat.le_add_right ..)

end Sweep

end
end Gacs.Paper.Gap15
