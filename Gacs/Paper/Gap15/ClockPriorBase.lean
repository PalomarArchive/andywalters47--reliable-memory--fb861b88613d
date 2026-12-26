module

public import Gacs.Paper.Gap15.ClockBodyDrift

/-! G · §16.4 → §20.2. The shrink reserve and both arm widths pay the initial balance when one interior clock reaches its first late age. A short ordinary prefix before that reading supplies the age floor on the arms. -/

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


def nearEnd (s : Level) (a : Time) := depthTime s a (2*s.Q)

def splitSpan (s : Level) := 2000000000000*s.Q

theorem near_end (s : Level) (a : Time) :
    nearEnd s a = a + ((2+1344*s.Q:ℕ):Time)*s.high :=
  depth_eq s a

theorem margin_date (a : Time) :
    EarlyStrip.margin j (nearEnd j.s a) =
      EarlyStrip.margin j a + ((2+1344*j.s.Q:ℕ):Time)*j.s.high := by
  rw [EarlyStrip.margin,near_end,EarlyStrip.margin,add_right_comm]

theorem margin_inside (a : Time) :
    EarlyStrip.margin j a ≤ nearEnd j.s a := by
  rw [EarlyStrip.margin,near_end]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ zero_le
  have q := (stages j.s).1
  exact_mod_cast (show 2820 ≤ 2+1344*j.s.Q by omega)

theorem near_price (s : Level) (drift : s.U ≤ n+10200010000*s.Q)
    (short : k ≤ 134) :
    splitReserve s n l k ≤ splitSpan s := by
  have := (stages s).1
  unfold splitReserve splitSpan
  omega

theorem close_base (aged : ∀ x v, a ≤ v → v ≤ EarlyStrip.margin j a →
    resident j.r j.h o ⟨x,v⟩ → j.s.U ≤ (headAt j.r j.h ⟨x,v⟩).age.val + 10200010000*j.s.Q) :
    Intact.initial j o a b (EarlyStrip.margin j a+(splitSpan j.s:Time)*j.s.high) := by
  intro x v lo early _ now
  have high := aged x v lo early now.1
  apply add_le_add early
  apply mul_le_mul_of_nonneg_right _ zero_le
  apply Nat.cast_le.mpr
  exact near_price _ (by simpa only [age,zero_mul,add_zero] using high)
    (cutCalls_cap _ (march_range _).2 (by decide))

end Stage

end
end Gacs.Paper.Frontier
