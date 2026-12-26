module

public import Gacs.Paper.Uniform.LiveMailPlan

/-! §18.1. The actual adjacent peer operators select
either the preceding mailbox in this colony or the right
side of the two-lane seam, with the received Adj bit. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Twelve Seventeen Template Access Mail
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t : ℕ}

variable {k : Bool} {u : Ten.Input Card} {f : Field}

theorem inbound (a : link s u (!k) = .same) (l : Bool) :
    incoming s u k l f = ⟨(u.side (!k)).mail k l f,track k l f⟩ := by
  unfold link at a
  simp only [incoming,Bool.false_eq_true,↓reduceIte,a,path]
  cases (u.side (!k)).mail k l f <;> rfl

theorem outbound (a : link s u k = .same) (l : Bool) :
    forward s u k l f = (u.side k).mail k l f := by
  unfold link at a
  rw [forward,a]; rfl

theorem crossing (a : link s u (!k) = .touching) :
    incoming s u k true f =
    ⟨((u.side (!k)).mail k false f).map (stamped .touching),track k false f⟩ := by
  unfold link at a
  simp only [incoming,Bool.false_eq_true,↓reduceIte,a]; rfl

theorem noBack (a : link s u (!k) = .touching) : incoming s u k false f = ⟨none,0⟩ := by
  unfold link at a
  simp only [incoming,Bool.false_eq_true,↓reduceIte,a]; rfl

theorem acrossEdge (a : link s u k = .touching) :
    forward s u k false f = (u.side k).mail k true f := by
  unfold link at a
  rw [forward,a]; rfl

theorem noFurther (a : link s u k = .touching) : forward s u k true f = none := by
  unfold link at a
  rw [forward,a]; rfl

theorem atZero (s : Level) (k : Bool) (old : Option Data) (g : Data) (t : ℕ)
    (h : 0 < t) (e : t < Mail.period s) :
    landed s k old g t 0 = stream s k g t s.Q := by
  have q := (stages s).1
  unfold Mail.period at e
  unfold landed stream Mail.index
  simp only [decide_true,add_zero,ite_eq_right (show ¬(t:ℤ) ≤ 0 by omega)]
  by_cases u : t = 1
  · subst t
    rw [ite_eq_left (by omega : ((1:ℕ):ℤ) = 0+1),ite_eq_right (by unfold Mail.rank;omega)]
  have b : within s (Mail.rank s t s.Q) := by unfold within Mail.rank;omega
  rw [ite_eq_right (by omega : ¬(t:ℤ) = 0+1),ite_eq_left ⟨b.1,b.2.le,b.2⟩,max_eq_right b.1]

theorem atMinus (s : Level) (k : Bool) (old : Option Data) (g : Data) (t : ℕ)
    (e : t < Mail.period s) :
    (stream s k g t (s.Q-1)).map (stamped .touching) = landed s k old g t (-1) := by
  have q := (stages s).1
  unfold Mail.period at e
  unfold landed stream Mail.index
  rw [ite_eq_right (by omega : ¬(t:ℤ) ≤ -1),
    show (s.Q:ℤ)+ -1 = s.Q-1 by omega]
  by_cases u : t = 0
  · subst t
    rw [ite_eq_left (by omega : ((0:ℕ):ℤ) = -1+1),ite_eq_right (by unfold Mail.rank;omega)]
    rfl
  have b : within s (Mail.rank s t (s.Q-1)) := by unfold within Mail.rank;omega
  have u := b.1
  have v := b.2
  rw [ite_eq_right (by omega : ¬(t:ℤ) = -1+1),ite_eq_left (by omega),max_eq_right (by omega)]
  rfl

end
end Gacs.Paper.Uniform.Live.Desk.Wave

