module

public import Gacs.Paper.Gap15.ClockParent
public import Gacs.Paper.Gap15.ClockBank

/-! G · §16.4 → §20.2. Pay the outstanding read and any restored March timer at one abnormal activation or correction. Its trace may resume at a different address. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


theorem Timed.weaken (t : Timed r h a i k l) (le : l ≤ d) : Timed r h a i k d := by
  obtain ⟨c,z,y⟩ := t
  exact ⟨c,z.trans le,y⟩

theorem Reserved.weaken (t : Reserved r h a i k l n) (le : l ≤ d) :
    Reserved r h a i k d n :=
  fun z p s f u v => (t z p s f u v).weaken le

/-- One outstanding read plus the longest possible reloaded
countdown. Loss of an age and one link of radius are charged too. -/
def jumpFee := p₁+2+p₁+Seventeen.linkPrice

theorem Timed.restart (paid : Timed r h a i k d)
    (lo : i.t ≤ j.t) (hi : j.t < i.t+s.high)
    (ag : age r h i k ≤ age r h j l+1) (dist : radius r h i ≤ radius r h j+1)
    (rem : n ≤ p₁ + 1) :
    Reserved r h a j l (d+jumpFee) n := by
  obtain ⟨c,room,path⟩ := paid
  intro q _ level rad early late
  have last : q.t ≤ i.t + ((p₁+2:ℕ):Time) * s.high := by
    have b : 1 + n ≤ p₁+2 := by omega
    have e := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr b) (zero_le : (0:Time) ≤ s.high)
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at e
    exact late.le.trans ((add_le_add_left hi.le _).trans (by
      rw [add_assoc]; exact add_le_add_right e _))
  refine ⟨_,?_,.step path (.exception (p₁+2)) (lo.trans early) last⟩
  rw [level,rad]
  have x := Nat.mul_le_mul_left p₁ (show age r h i k - age r h j l ≤ 1 by omega)
  have y := Nat.mul_le_mul_left Seventeen.linkPrice
    (show radius r h i - radius r h j ≤ 1 by omega)
  rw [mul_one] at x y
  unfold jumpFee
  omega

end
end Gacs.Paper.Frontier
