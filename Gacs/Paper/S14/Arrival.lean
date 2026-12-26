module

public import Gacs.Paper.S14.Display

/-! One propagation step of 14.12 and 14.13.
The update read can be earlier than the switch
that made the letter observable. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {a : Reading s S D}
  (k : Computing a) {i : ℤ} {t u : Time}

def fees (a : Reading s S D) := 2*a.M.P.upper

include k

/-- Two upper dwell periods suffice for a
computation write based on a new observation. This
uses the test supports of the actual interval. -/
theorem pass_recent (l : i ∈ block a) (d : a.start ≤ u)
    (b : u+fees a ≤ t) (f : t ≤ a.stop) :
    ∃ v ∈ era a, u ≤ v ∧ v ≤ t ∧ passResult a i v (output a i t) := by
  have p : a.M.P.upper ≤ fees a := by rw [fees,two_mul]; exact le_self_add
  have q := (add_le_add d p).trans b
  have e : up a.M a.h (site a i) t := fun y j z =>
    (k.visible i l y ⟨le_of_add_le_add_right (q.trans z),j.trans f⟩).1
  have a' : observed a.M a.h (site a i) t := fun v j z =>
    k.sound i l v ⟨le_of_add_le_add_right (q.trans z.le),j.trans f⟩
  obtain ⟨v,m,n,s'⟩ := last_read k.test k.right k.finiteChanges e a' (le_add_self.trans q)
  have w := lt_of_add_lt_add_right (b.trans_lt n)
  have j := le_self_add.trans m
  have o : v ∈ era a := ⟨d.trans w.le,j.trans f⟩
  exact ⟨v,o,w.le,j,k.writes _ l _ o _ s'⟩

/-- Each endpoint reports its own address after
one such opportunity. -/
theorem end_reports (j : Bool) (l : (a.e j).val ∈ block a)
    (b : a.start+fees a ≤ t) (f : t ≤ a.stop) :
    (output a (a.e j).val t).ends j = a.e j := by
  obtain ⟨v,z,_,_,r,_⟩ := pass_recent k l le_rfl b f
  rw [r,(both_ends _ _ (k.phase _ l _ z)).1]
  rw [passEnd,ite_eq_right (k.boundary _ _ z)]
  exact Subtype.ext (k.address _ l _ z)

/-- One inward move of the measured end address
uses the neighbor's value at a real prior read. -/
theorem end_inward (j : Bool) (l : i ∈ block a) (g : i+sign j ∈ block a)
    (d : a.start ≤ u) (b : u+fees a ≤ t) (f : t ≤ a.stop) :
    ∃ v ∈ era a, u ≤ v ∧ v ≤ t ∧
      (output a i t).ends j = (output a (i+sign j) v).ends j := by
  obtain ⟨v,z,uv,vt,r,_⟩ := pass_recent k l d b f
  refine ⟨v,z,uv,vt,?_⟩
  rw [r,(both_ends _ _ (k.phase _ l _ z)).1]
  have m := same_row k l j g z
  have p : edgeZero (germView a i v) j := by
    unfold edgeZero
    rw [m,k.address _ g _ z]
    exact congrArg (·+sign j) (k.address _ l _ z).symm
  rw [passEnd,ite_eq_left p,m]

/-- Away from the center, one outward move of
the grow direction and the chosen bit uses the same
neighbor at the same read. -/
theorem bits_outward (j : Bool) (l : i ∈ block a) (g : i+sign (!j) ∈ block a)
    (arm' : if j then center s < i else i < center s)
    (d : a.start ≤ u) (b : u+fees a ≤ t) (f : t ≤ a.stop) :
    ∃ v ∈ era a, u ≤ v ∧ v ≤ t ∧
      (output a i t).dir = (output a (i+sign (!j)) v).dir ∧
      (output a i t).dominant = (output a (i+sign (!j)) v).dominant := by
  obtain ⟨v,z,uv,vt,_,r,m⟩ := pass_recent k l d b f
  have c : outward (germView a i v).center.toCell j := by
    change if j then center s < (output a i v).addr.val else
      (output a i v).addr.val < center s
    rw [k.address _ l _ z]
    exact arm'
  obtain ⟨y₁,y₂⟩ := relays _ (a.choose _) (k.phase _ l _ z) j c
    (a.M.L.rand (a.h (site a i) v))
  rw [same_row k l _ g z] at y₁ y₂
  exact ⟨v,z,uv,vt,r.trans y₁,m.trans y₂⟩

end
end Gacs.Paper.Fourteen
