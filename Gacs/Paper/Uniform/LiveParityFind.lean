module

public import Gacs.Paper.Uniform.LiveParityLocate

/-! §19.3 → Tracks.pack. An explicit inverse for each low
payload ordinal. It folds the two sides, skips precisely the
missing lane of a short group and undoes the check exchange. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


namespace Address

def unrank (p g y : ℕ) := if g < 8*p ∧ g < 8*(y+1) then y+1 else y

variable {p H x g y : ℕ}

theorem hit (e : y < Stripes.pitch p g) :
    let j := unrank p g (y/54)
    j < p ∧ ¬(8*j ≤ g ∧ g < 8*j+8) ∧ Stripes.rank p g j = y/54 := by
  intro j
  unfold Stripes.pitch at e
  unfold j unrank Stripes.rank
  split at e <;> split_ifs <;> omega

structure Found (p H n i : ℕ) where
  side : Bool
  j : Fin p
  y : Fin n
  k : Fin (54*p)
  exactAt : ∀ b : 8*j.val+8 ≤ n, ∀ A : ℕ,
    Layout.dataAt p A H side (Stripes.exchange b (Fin.castAdd 8 y)).val j.val k.val = A+i

def find (p₂ : 2 ≤ p) (enough : 8*p ≤ n) (l : H = n*(54*p)) (i : ℕ)
    (inRange : i < p*(2*H)) : Found p H n i := by
  have pp : 0 < p := by omega
  let c := i/p
  let s := decide (H ≤ c)
  let z := Stripes.fold H c
  have e : c < 2*H := (Nat.div_lt_iff_lt_mul pp).mpr (by rw [Nat.mul_comm];exact inRange)
  have h : z < H := by unfold z Stripes.fold;omega
  have f : Stripes.half H s z = c := by
    unfold Stripes.half s z Stripes.fold
    split <;> rename_i b <;> simp only [decide_eq_true_eq] at b <;> omega
  let g : Fin (n+8) := ⟨groupAt p z, index p₂ enough l h⟩
  let r := z-Stripes.first p g.val
  have w : r < Stripes.pitch p g := located p₂ z
  obtain ⟨jlt,good,ranked⟩ := hit w
  let j : Fin p := ⟨unrank p g.val (r/54),jlt⟩
  have v : 8*j.val+8 ≤ n := by omega
  let E := Stripes.exchange v
  have inf : (E.symm g).val < n := Nat.lt_of_not_ge (mt (Stripes.missing v g).mp good)
  let y := (⟨(E.symm g).val,inf⟩ : Fin n)
  have klt : p*(r%54)+i%p < 54*p := by
    have a := Nat.mul_le_mul_left p (show r%54+1 ≤ 54 by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm p 54] at a
    have b := Nat.mod_lt i pp
    omega
  let k : Fin (54*p) := ⟨p*(r%54)+i%p,klt⟩
  refine ⟨s,j,y,k,?_⟩
  intro b A
  have same : Stripes.exchange b (Fin.castAdd 8 y) = g :=
    (E.apply_symm_apply g)
  have sl : k.val/p = r%54 := by
    rw [show k.val = p*(r%54)+i%p from rfl,Nat.mul_add_div pp,Nat.div_eq_of_lt (Nat.mod_lt i pp),
      Nat.add_zero]
  have off : k.val%p = i%p := by
    change (p*(r%54)+i%p)%p=_
    rw [Nat.mul_add_mod,Nat.mod_mod]
  have dn : Stripes.data p g j k = z := by
    change Stripes.first p g + 54 * Stripes.rank p g j + k.val/p = _
    rw [sl,show Stripes.rank p g j = r/54 from ranked,Nat.add_assoc,Nat.div_add_mod]
    exact Nat.add_sub_of_le (bracket p₂ z).1
  rw [Layout.dataAt,same,dn,f,off,Nat.add_assoc]
  exact congrArg (A+·) (Nat.div_add_mod i p)

end Address


end
end Gacs.Paper.Uniform.Live.Parity

