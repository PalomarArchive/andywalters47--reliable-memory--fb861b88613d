module

public import Gacs.Paper.S04.Recognition

/-! Example 4.7 applied to configurations. Its zero address
may itself be the all-zero child. The second test still detects
a nonblank child, hence the true start, with no assumption
of a common space alignment. -/

@[expose] public section

namespace Gacs.Paper.Example47
noncomputable section

variable {B : ℕ} {fill : Letter} {a w : Config ℤ Letter} {x : ℤ}

/-- An all-zero unused position has the zero address. -/
theorem blank_zero : atAddress addr blank 0 := by
  funext i
  change false = Nat.testBit 0 i.val
  simp

/-- Under the prescribed emission into an otherwise blank
line, every normal sliding word begins at a true upper base. -/
theorem genuine (enc : emits (code fill) vacancy B a w)
    (gaps : filled vacancy B 31 blank a w)
    (h : normal (segment B 31 w x)) : occupied vacancy (a x) := by
  have two : ¬atAddress addr (w (x+B)) 0 := by
    simpa only [segment,seat,Fin.val_one,Nat.cast_one,one_mul] using h.2 1 (by decide)
  have notempty : w (x+B) ≠ blank := fun eq => two (eq.symm ▸ blank_zero)
  obtain ⟨y,on,i,same⟩ := gaps _ notempty
  have found (j : Fin 31) : atAddress addr (w (seat y B j)) j := by
    change atAddress _ (segment B 31 w y j) _
    rw [enc y on]
    exact addressed _ _ _
  have nz : i.val ≠ 0 := by
    intro z
    have eq : i = 0 := Fin.ext z
    apply two
    rw [same,eq]
    exact found _
  let j : Fin 31 := ⟨i.val-1,by omega⟩
  have pred : x = seat y B j := by
    have e : i.val = j.val+1 := by unfold j; dsimp; omega
    rw [seat,e,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc] at same
    exact add_right_cancel same
  have start : atAddress addr (w x) 0 := by
    simpa only [segment,seat,Fin.val_zero,Nat.cast_zero,zero_mul,add_zero] using h.1
  rw [pred] at start
  have zero := address_unique (found j) start
  rw [pred,zero,seat,Fin.val_zero,Nat.cast_zero,zero_mul,add_zero]
  exact on

/-- On the actual 31-child code from p. 27, conflict filtering
after sliding decoding recovers every valid upper row. This
handles shifted blocks, gaps and any positive body size. -/
theorem configuration_inverse (enc : emits (code fill) vacancy B a w)
    (gaps : filled vacancy B 31 blank a w) (good : separated vacancy (31*B) a) :
    decodeConfig (code fill) vacancy B w = a := by
  apply recovered_configuration enc good
  intro y off
  have b : a y = blank := off
  rw [b]
  exact by_contra fun err => genuine enc gaps (normal_of_accepted err) off

end
end Gacs.Paper.Example47
