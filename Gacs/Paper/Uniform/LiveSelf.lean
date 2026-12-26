module

public import Gacs.Paper.Uniform.LiveWaveDates

/-! §19.5. Two earlier occupied reads initialize the
header registers. The ordinary 132/65 service trace then
provides every division step, without a supplied self-bit. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.Trace
open Twelve Template Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {z : Sample} (w : Trace v z)
  (b : Funded v z) (r : Fin 3) {i : ℤ} (a : inside z.bottom i)

include b a

theorem early_tick (t : ℕ) (l : prelude z.bottom i r ≤ t) (u : t < nextRound z.bottom r) :
    Eval.active (w.row t i) ∧ Eval.tick (w.row t i) = offset z.bottom i r t := by
  obtain ⟨x,y⟩ := Wave.progress _ _ _ b.quarter.1 l u
  have h := w.progress (u.trans_le (horizon _ _)) a r x y
  exact ⟨h.1,h.2.1⟩

theorem reset : Eval.reset (w.row (loadAt z.bottom i r) i).blur := by
  obtain ⟨h,_,g⟩ := ordered _ _ r a b.quarter.1
  have e := load_succ z.bottom i r
  obtain ⟨o,d⟩ := w.early_tick b r a (loadAt z.bottom i r) (by omega) (by omega)
  refine ⟨o,?_⟩
  change Eval.tick (w.row _ i) = 2*Eval.unit (w.row _ i).s
  rw [d,w.level _ _ a,offset,initialized]
  omega

def past : History v (w.row (loadAt z.bottom i r) i) := by
  let u := prelude z.bottom i r
  let k := loadAt z.bottom i r
  have h := prior _ _ r a b.quarter.1
  have g : u + 2 + z.bottom.Q ≤ k := (ordered _ _ r a b.quarter.1).1
  have e : k < nextRound z.bottom r := by
    have q := (ordered _ _ r a b.quarter.1).2.2
    have f := load_succ z.bottom i r
    unfold k; omega
  have f : k < 132*z.bottom.process := h
  have t (x : ℕ) (l : x < k-u) : u+x < 132*z.bottom.process := by omega
  refine { sample := fun n => w.row (u+n) i
           endAt := k-u
           reached := ?_
           prep := ?_
           later := ?_
           paid := ?_
           clean := fun x l => w.legal _ (t x l) _ a
           active := fun x l => w.live (t x l) a
           room := fun x _ => w.roomAt _ a
           level := fun x _ => (w.level _ _ a).trans (w.level _ _ a).symm
           address := fun x l => (w.ordinal (t x l) a).trans (w.ordinal h a).symm
           previous := ?_ }
  · rw [Nat.add_sub_cancel' (by omega : u ≤ k)]
  · change Eval.tick (w.row (u+1) i) < Eval.unit (w.row (u+1) i).s
    rw [w.level _ _ a,(w.early_tick b r a (u+1) (Nat.le_succ u) (by omega)).2]
    exact boundary _ _ _ b.quarter.1 rfl
  · intro x l y
    change ¬ Eval.tick (w.row (u+x) i) < Eval.unit (w.row (u+x) i).s
    rw [w.level _ _ a,(w.early_tick b r a (u+x) (Nat.le_add_right _ _) (by omega)).2]
    exact not_lt.mpr (Wave.ready _ _ _ (Nat.add_le_add_left l u))
  · unfold Boot.atDigit
    rw [w.ordinal h a]
    unfold inside at a
    omega
  intro x l
  rw [← Nat.add_assoc]
  exact w.switch _ (t x l) _ a

end
end Gacs.Paper.Uniform.Live.Desk.Wave.Trace

