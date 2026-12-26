module

public import Gacs.Paper.Uniform.BootReads

/-! I → 19.5. At two successive occupied writes the input
of Param 0 is exactly the first address, derived from its
old raw cell. Query p+1+i returns bit i of the complete
rules used on both writes. The bit orientation is the one
in the standard evaluator's input. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Boot
open Nine Twelve Frontier
open scoped Classical
noncomputable section

variable (v : Writer)
def N := (Nine.rules.write (v.rules calls)).length
def P := (Process.startText (v.rules calls)).length
theorem number_eq : N v = length (v.rows calls) := reflects _
theorem prefix_eq : P v = p (length (v.rows calls)) := startup _

theorem room (z : Sample) (A : ℕ)
    (h : (Fabric.bill (v.rules calls) A z.bottom z.slots).space + 1 ≤ z.bottom.Q) :
    1 + P v + N v < z.bottom.Q := by
  let m := (Nine.text (v.rules calls) z.F).length
  have k := base_length (v.rules calls) m z.q
  change lengthBound (v.rules calls) m z.q + 1 + 1 ≤ z.bottom.Q at h
  have j : N v ≤ m := by unfold m N; rw [text_length]; omega
  unfold P
  omega

variable (x : Sample) (g : Ports x)
theorem capacity : x.s.Q ≤ 2^width x := by
  have h : 5*x.s.Q ≤ 2^width x := Nat.le_pow_clog (by decide) _
  omega

theorem proper_address (h : Table.clean x) (j : fits x) (l : live x) :
    cursor (observe v x g) = ordinal x := by
  have k := x.data.center.2.1.core.val.addr.property
  rw [Set.mem_Ico] at k
  have b : 5*x.bottom.next.Q ≤ 2^width x := Nat.le_pow_clog (by decide) _
  rw [written_address v x g h j l,Nat.mod_eq_of_lt]
  unfold ordinal
  omega

theorem metadata (h : Table.clean x) (j : fits x) (l : live x)
    (e : 1 + P v + N v < x.s.Q) :
    stated (observe v x g) = N v ∧ prefixed (observe v x g) = P v := by
  have a := capacity x
  rw [written_number v x g h j l,written_prefix v x g h j l,← prefix_eq v,← number_eq v]
  exact ⟨Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)⟩

theorem query (k : Ports (observe v x g)) (h : Table.clean x) (j : fits x) (l : live x)
    (h' : Table.clean (observe v x g)) (l' : live (observe v x g)) :
    value (observe v (observe v x g) k) =
      (Nine.bitAt (Nine.rules.write (v.rules calls)) (ordinal x - (1 + P v))).toNat := by
  rw [written_reply v _ k h' j l',reply,proper_address v x g h j l,prefix_eq]
  rfl

theorem reproduced (k : Ports (observe v x g)) (h : Table.clean x) (j : fits x)
    (l : live x) (h' : Table.clean (observe v x g)) (l' : live (observe v x g))
    (i : Fin (N v)) (a : ordinal x = 1 + P v + i.val) :
    value (observe v (observe v x g) k) = ((Nine.rules.write (v.rules calls))[i.val]'i.isLt).toNat := by
  rw [query v x g k h j l h' l',a,Nat.add_sub_cancel_left,Nine.bitAt,
    List.getElem?_eq_getElem (show i.val < (Nine.rules.write (v.rules calls)).length from i.isLt)]
  rfl

end
end Gacs.Paper.Uniform.Template.Boot
