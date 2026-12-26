module

public import Gacs.Paper.Gap15.ClockRefugeSeed

/-! G · §16.4 → §20.2. A two-dwell ordinary row protects a central clock through sixty-two million upper dwell times of the lower machine. Each observed switch is tested on the actual local rule. No post-island clock comparison is assumed. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}


open Fifteen Gap15

theorem reserve_column {i : ℕ} (f : funded j.s) (z : inside j.s i n)
    (warm : a+2*j.M.P.upper ≤ b)
    (seed : ∀ w ∈ Set.Icc a b, members j.r j.h o w ∧
      ∀ k, around i n k → (stateRow j.r j.h o w k).age.val+n < j.s.U-1)
    (clean : j.cleanStrip o i n a t)
    (bt : b ≤ t) (cost : t ≤ b+n*(j.M.P.lower/4)) :
    ∀ w ∈ Set.Icc a t, j.Strip o i 0 w ∧
      ∀ k, around i 0 k → (stateRow j.r j.h o w k).age.val < j.s.U-1 := by
  refine reserve_cone (m:=0) (n:=n) f ?_ warm ?_ ?_ bt cost
  · rwa [Nat.zero_add]
  · rwa [Nat.zero_add]
  · rwa [Nat.zero_add]

namespace BodyStrip
variable {j} {i : ℕ} (r₀ : j.BodyStrip o a b m)
include r₀

theorem ordinary_span (core : Core j.s i) (warm : a+2*j.s.high ≤ b)
    (duration : t ≤ b+62000000*j.s.high) (start : b ≤ t)
    (dry : j.cleanStrip o i 1000000000 a t) :
    MemberRun j.A (Nineteen.place j.s o i) b t ∧
      ∀ w ∈ Set.Icc b t, (stateRow j.r j.h o w i).age.val < j.s.U-1 := by
  have date : a+j.s.high ≤ b :=
    (add_le_add le_rfl (by rw [two_mul];exact le_self_add)).trans warm
  have cover := j.reserve_column r₀.fund
    core.space warm (r₀.reserve_seed core date) dry start
    (duration.trans (add_le_add le_rfl (cone_price j.s)))
  have band (w : Time) (g : w ∈ Set.Icc b t) : w ∈ Set.Icc a t :=
    ⟨(le_self_add.trans date).trans g.1,g.2⟩
  have self : around i 0 i := ⟨le_rfl,le_rfl⟩
  have run : MemberRun j.A (Nineteen.place j.s o i) b t :=
    ⟨j.ground,start,fun w g => (cover _ (band w g)).1.life i self,
      fun w g => dry i (self.weaken (Nat.zero_le _)) w (band w g)⟩
  exact ⟨run,fun w g => (cover _ (band w g)).2 i self⟩

theorem rollback (core : Core j.s i) (warm : a+2*j.s.high ≤ b)
    (duration : t ≤ b+62000000*j.s.high) (start : b ≤ t)
    (dry : j.cleanStrip o i 1000000000 a t) :
    (stateRow j.r j.h o b i).age.val ≤
      (stateRow j.r j.h o t i).age.val + 124000002 := by
  obtain ⟨run,safe⟩ := r₀.ordinary_span core warm duration start dry
  have delta : 2*(62000000 : ℕ)+2 = 124000002 := by norm_num
  rw [← delta,← Nat.add_assoc]
  apply j.retreat (n:=62000000) run
  · rw [Nat.cast_ofNat]
    exact duration
  exact safe

theorem forward_drift (core : Core j.s i) (warm : a+2*j.s.high ≤ b)
    (duration : t ≤ b+62000000*j.s.high) (start : b ≤ t)
    (dry : j.cleanStrip o i 1000000000 a t) :
    (stateRow j.r j.h o t i).age.val ≤
      (stateRow j.r j.h o b i).age.val + 124000002 := by
  obtain ⟨run,safe⟩ := r₀.ordinary_span core warm duration start dry
  have delta : 2*(62000000 : ℕ)+2 = 124000002 := by norm_num
  rw [← delta,← Nat.add_assoc]
  apply j.body_drift (n:=62000000) run
  · rw [Nat.cast_ofNat]
    exact duration
  exact safe

end BodyStrip


end Stage

end
end Gacs.Paper.Frontier
