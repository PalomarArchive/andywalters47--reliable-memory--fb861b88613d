module

public import Gacs.Paper.Gap15.ClockTerminalPort

/-! G · §16.4 → §20.2. A zero-age arm has no outward exemption. Its farther support is another zero on this arm or a terminal nonmember. An ordinary member at the last age is too close to the center to cover the arm across the cut. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


variable {d : Bool} {c r : Cell s}

theorem zero_uncovered (m : c.kind ≠ .member) (g : c.kind ≠ .germ)
    (young : c.age.val = 0) : ¬protectedNow c d := by
  rintro (h | ⟨_,h⟩ | ⟨_,k,_⟩ | h)
  · exact m h.1
  · rcases h with h|h <;> exact (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt h.1)) young
  · omega
  exact g h.1

theorem arm_beyond (outside : arm s d c.addr.val) (leg : Twelve.legal r.toHead)
    (far : ahead c r) : r.kind ≠ .member := by
  intro h
  have ix : innerAddr s r.addr.val := by simpa only [Twelve.legal,h] using leg
  unfold innerAddr at ix
  unfold Thirteen.ahead centerDist center at far
  rw [lt_abs] at far
  cases d
  · change c.addr.val < 0 at outside
    rw [abs_of_nonpos (show c.addr.val - (s.Q:ℤ)/2 ≤ 0 by omega)] at far
    omega
  change (s.Q:ℤ) ≤ c.addr.val at outside
  rw [abs_of_nonneg (show 0 ≤ c.addr.val - (s.Q:ℤ)/2 by omega)] at far
  omega

theorem arm_further (outside : arm s d c.addr.val)
    (addr : r.addr.val = c.addr.val + sign d) :
    ahead c r ∧ centerDist c + 1 = centerDist r := by
  unfold Thirteen.ahead centerDist center
  rw [addr]
  cases d
  · change c.addr.val < 0 at outside
    simp only [sign,Bool.false_eq_true,ite_false]
    rw [abs_of_nonpos (show c.addr.val - (s.Q:ℤ)/2 ≤ 0 by omega),
      abs_of_nonpos (show c.addr.val + -1 - (s.Q:ℤ)/2 ≤ 0 by omega)]
    omega
  change (s.Q:ℤ) ≤ c.addr.val at outside
  simp only [sign,ite_true]
  rw [abs_of_nonneg (show 0 ≤ c.addr.val - (s.Q:ℤ)/2 by omega),
    abs_of_nonneg (show 0 ≤ c.addr.val + 1 - (s.Q:ℤ)/2 by omega)]
  omega

theorem arm_tether (outside : arm s d c.addr.val)
    (leg : Twelve.legal r.toHead) (g : c.kind ≠ .germ) (young : c.age.val = 0)
    (rel : siblings c r d) :
    r.kind ≠ .member ∧ ((r.kind ≠ .germ ∧ r.addr.val = c.addr.val + sign d ∧
      r.age.val = 0) ∨ r.age.val = s.U-1) := by
  rcases rel.2.2.1 with k|k
  · have far := (arm_further outside k.2.1).1
    refine ⟨arm_beyond outside leg far,.inl ⟨mt k.2.2.1.mpr g,k.2.1,?_⟩⟩
    have l := (k.1.resolve_right (fun p => far.asymm p.1)).2
    unfold Thirteen.layer at l
    omega
  rcases k.crossing with h|h
  · exact ⟨arm_beyond outside leg h.1,.inr h.2.2⟩
  have z := h.2.2
  have hu : s.U = s.stop+4*s.Q := rfl
  have := (stages s).1
  omega


end
end Gacs.Paper.Frontier
