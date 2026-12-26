module

public import Gacs.Paper.Uniform.LiveMailSink

/-! §18.1. The second half of the same sweep, including
the final address. A saturated destination keeps the one
correct value when it cannot pass the earlier letter. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Mail
open Twelve
noncomputable section

namespace Receiving
variable {s : Level} {k : Bool} {j : ℤ} {f : Field} {u : Ten.Input Card}
    {old : Option Data} {g : Data} {t : ℕ} (r : Receiving s k f u old g t j)
    (late : j+1 < (t:ℤ))
include r late

private theorem here : within s (index s t j) := by
  have a := r.bounds
  unfold within at a
  unfold within index rank
  omega

private theorem fromBack : within s (index s t (j-1)) := by
  have a := r.bounds
  have b := r.time
  unfold period at b
  unfold within at a
  unfold within index rank
  omega

private theorem ok : ordered k (some (mark s k true g (index s t j)))
    (forward s u k true f) = true := by
  rw [r.ahead]
  split
  next h =>
    rw [landed,ite_eq_right (by omega)]
    split
    · rfl
    next e =>
      have b := r.bounds.1
      have c : within s (index s t (j+1)) := by unfold within index rank; omega
      exact (compare _ _ _ _ _ (r.here late) c (by unfold index rank; omega)).1
  rfl

private theorem granted (dec : index s t (j-1) < index s t j) (a : j ≤ index s t (j-1)) :
    ack s u k true f (mark s k true g (index s t j)) = true := by
  have y := (r.here late).2
  have n : j+1 < s.Q := by omega
  have k₀ : j+1+1 < (t:ℤ) := by unfold index rank at *; omega
  have e : index s t (j+1) = index s t j := by unfold index rank at *; omega
  rw [ack,r.ahead,ite_eq_left n,landed,ite_eq_right (by omega),ite_eq_right (by omega),e,
    r.same n]
  exact identical _

private theorem relay :
    destination s u k f = landed s k old g (t+1) j := by
  have a := r.center
  have b := r.behind
  rw [landed,ite_eq_right (by omega),ite_eq_right (by omega)] at a b ⊢
  have legal (d : Bool) : before .guarded u.center.here k true
      (some (mark s k true g (index s t j))) d = true := by
    rw [goes _ _ r.position (r.here late) d,index,decide_eq_true (le_max_left _ _)]
  by_cases early : index s t (j-1) < j
  · rw [show index s (t+1) j = index s t j by unfold index rank at *; omega]
    exact priorLand a b (r.ok late) legal ((goes _ _ r.position (r.fromBack late) k).trans
      (decide_eq_false (by omega)))
  have bound : index s t (j-1) ≤ index s t j ∧ index s t j ≤ index s t (j-1)+1 := by
    unfold index rank at *
    omega
  rw [show index s (t+1) j = index s t (j-1) by unfold index rank at *;omega]
  rcases bound.1.eq_or_lt with e|e
  · rw [e] at b ⊢
    exact sameLand a (r.ok late) legal b
  refine nextLand a b (r.ok late) legal ?_
    (compare _ _ _ _ _ (r.fromBack late) (r.here late) bound).2
    (r.granted late e (by omega))
  rw [goes _ _ r.position (r.fromBack late) k,decide_eq_true (by omega)]

omit late in
theorem step : destination s u k f = landed s k old g (t+1) j := by
  rcases lt_trichotomy (t:ℤ) j with l|l|l
  · exact r.prior l
  · exact r.hole l
  by_cases h : (t:ℤ) = j+1
  · exact r.first h
  exact r.relay (by omega)

end Receiving

end
end Gacs.Paper.Uniform.Live.Mail

