module

public import Gacs.Paper.Gap15.ClockDoomHole
public import Gacs.Paper.Gap15.RimStrip

/-! G · §16.4 → §20.2. The physical guard pays for the full centre-loss interval and the decoder lookback. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15
namespace Doom

open Seventeen.Locus
variable {j}


def expiry (s : Level) (a : Time) := a + s.high + (Nineteen.lookback s:Time)

theorem priced (s : Level) (a : Time) : byTime s a (expiry s a) (24*s.Q) := by
  have eq : (Nineteen.lookback s:Time) = (2*s.Q:Time)*s.high := by
    unfold Nineteen.lookback Level.high;push_cast;rfl
  have q : (1:Time) ≤ s.Q := by exact_mod_cast (show 1 ≤ s.Q by have := (stages s).1;omega)
  have r := (limits s).2.2.2.2
  unfold byTime expiry
  rw [eq,add_assoc]
  apply add_le_add le_rfl
  push_cast
  calc
    s.high+2*s.Q*s.high ≤ 4*s.Q*s.high := by
      have g : (1:Time) ≤ 2*s.Q := q.trans (by rw [two_mul];exact le_self_add)
      have l := mul_le_mul_of_nonneg_right g (zero_le : 0 ≤ s.high)
      rw [one_mul] at l
      exact (add_le_add_left l _).trans_eq (by ring)
    _ = 2*s.Q*(2*s.high) := by ring
    _ ≤ 2*s.Q*(3*s.low) := mul_le_mul_of_nonneg_left r zero_le
    _ = _ := by ring

theorem watch {c : Time} (f : Gap15.funded j.s) (dry : j.rimClear o u b)
    (paid : u+2*j.s.high < a) (endAt : c ≤ b) (cap : c ≤ expiry j.s a)
    (row : members j.r j.h o a) (start : closedRow j o (atTime j.h a))
    (cold : coldRow j o a) : Span j o a c ∧ j.pitchGuard o a c := by
  have warm : u+j.s.high < a :=
    lt_of_le_of_lt (add_le_add le_rfl (by rw [two_mul];exact le_self_add)) paid
  have ready : j.s.high ≤ a := le_add_self.trans warm.le
  have localCheck (k : ℕ) (on : k < j.s.Q) (v : Time) (h : v ∈ Set.Icc a c) :
      guard j.M j.h (Nineteen.place j.s o k) v true :=
    dry _ (j.rim_self on) _ (warm.trans_le h.1) (h.2.trans endAt)
  have col (k : ℕ) (on : k < j.s.Q) : Column j.A (Nineteen.place j.s o k) a c := by
    refine ⟨j.ground,rfl,rfl,rfl,ready,?_,?_⟩
    · intro v h _
      have test := localCheck k on v ⟨h.1.le,h.2⟩
      exact ⟨⟨fun _ l => False.elim ((ready.trans_lt h.1).not_ge l),fun _ => test⟩,test⟩
    intro side v h
    exact j.rim_view dry (j.rim_side on side) (not_le.mpr (paid.trans_le h.1)) (h.2.trans endAt)
  have ample : stopAt j.s + 24*j.s.Q < j.s.U-1 := by
    have l := f.fit.2.2
    have := (stages j.s).1
    unfold shrinkAges at l
    omega
  exact ⟨⟨f,row,start,cold,col,cap.trans (priced _ _),ample⟩,localCheck⟩
end Doom


end Stage

end
end Gacs.Paper.Frontier
