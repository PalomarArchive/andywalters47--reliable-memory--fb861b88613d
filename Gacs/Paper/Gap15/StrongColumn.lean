module

public import Gacs.Paper.Gap15.ClearAge
public import Gacs.Paper.Gap15.Horizon

/-! G → inference at an exposed member. Reconstruct the preceding interior member interval from raw survival alone. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d) {x y : ℤ} {r : Bool} {a b u v t : Time} {i k : ℕ}

open Gap15 Seventeen.Locus
variable {m n : ℕ}

/-- The partial dwell at the beginning costs at most one
upper period in addition to the charged split interval. -/
theorem split_ticks {s : Level} (paid : u+(n:Time)*s.low ≤ t)
    (old : a < u+s.high) (bound : t ≤ a+splitDuration s) :
    n ≤ splitYears := by
  have h : (n:Time)*s.low ≤ s.high + splitDuration s := by
    apply le_of_add_le_add_left (a:=u)
    rw [← add_assoc]
    exact (paid.trans bound).trans (add_le_add_left old.le _)
  have q := (limits s).2.2.2.2
  apply (Nat.cast_le (α:=Time)).mp
  apply le_of_mul_le_mul_right _ (limits s).2.2.1
  have e : 1 ≤ (splitCharge:Time) := by
    exact_mod_cast (show 1 ≤ splitCharge by decide)
  have c : s.high ≤ splitDuration s := le_mul_of_one_le_left zero_le e
  refine h.trans ((add_le_add_left c _).trans ?_)
  unfold splitYears splitDuration
  push_cast
  calc
    _ = (splitCharge:Time)*(2*s.high) := by ring
    _ ≤ (splitCharge:Time)*(3*s.low) := mul_le_mul_of_nonneg_left q zero_le
    _ ≤ 6*splitCharge*s.low := by
      rw [←mul_assoc,mul_comm (splitCharge:Time) 3]
      gcongr
      norm_num

/-- Extract all paid writes along an actual uninterrupted live
column. A window starting partway through a dwell needs no
fictional switch at its first date. -/
theorem split_back (fund : Gap15.funded j.s)
    (warm : j.A.M.P.upper ≤ a) (span : t ≤ a+splitDuration j.s)
    (ord : a ≤ t) (seen : ∀ v ∈ Set.Icc a t, viewed j.A x v)
    (active : ∀ v ∈ Set.Icc a t, (j.occupant x v).kind.live)
    (mem : member j.A x t) (age : away (j.occupant x t) (m+splitYears)) :
    member j.A x a ∧ away (j.occupant x a) m := by
  obtain ⟨w,wt,early,sw⟩ := recent_live j.ground (seen a ⟨le_rfl,ord⟩)
    (active a ⟨le_rfl,ord⟩) warm
  have g := j.ground.regular
  obtain ⟨b,bt,stamp,first,last⟩ := Thirteen.latest g.right g.finite x a
  have from₀ : a < b+j.A.M.P.upper := early.trans_le (add_le_add_left (last _ wt sw) _)
  have live (v : Time) (l : v ∈ Set.Icc b t) : (j.occupant x v).kind.live := by
    rcases le_total a v with h|h
    · exact active v ⟨h,l.2⟩
    have eq : j.A.h x v = j.A.h x a := by
      by_contra diff
      obtain ⟨c,d,y,z⟩ := change_between g.right h (Ne.symm diff)
      exact d.not_ge ((last _ y z).trans l.1)
    change (j.A.F (j.A.h x v)).kind.live
    rw [eq]
    exact active a ⟨le_rfl,ord⟩
  have c : Occupation j.A x b t := by
    refine ⟨j.ground,stamp,bt.trans ord,fun v l => (j.ground.letters _ (live v l)).1,?_⟩
    intro v l _
    have g₀ := j.A.M.P.pos.trans_le j.A.M.P.ordered
    apply arm_self
    exact (seen (max a v) ⟨le_max_left _ _,max_le ord l.2⟩ v (le_max_right _ _)
      (max_lt (from₀.trans_le (add_le_add_left l.1.le _)) (lt_add_of_pos_right _ g₀))).2
  obtain ⟨z,zt,k,end',paid,list,test⟩ := c.history
  have ticks := split_ticks (n:=k.n) (s:=j.s) (u:=b) (t:=z) paid from₀ (zt.trans span)
  let w' (i) := j.A.h x (k.t i)
  have trans (i) (l : i < k.n) : liveChange j.A (w' i) (w' (i+1)) :=
    ⟨test i l,live _ (list i l.le),live _ (list _ l)⟩
  have fin : w' k.n = j.A.h x t := by unfold w'; rw [k.last,end']
  have begin₀ : w' 0 = j.A.h x a := by unfold w'; rw [k.first,first]
  have am : away (j.A.F (w' k.n)).toCell (m+k.n) := by
    rw [fin]
    change away (j.occupant x t) _
    unfold away at *
    omega
  have h := j.paid_members fund trans (by rw [fin]; exact mem) am
  rw [begin₀] at h
  exact h

end Stage
end
end Gacs.Paper.Frontier
