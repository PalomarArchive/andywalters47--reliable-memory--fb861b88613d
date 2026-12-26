module

public import Gacs.Paper.S17.RimCells

/-! G → F. The actual 14.19 donor in a short end strip always points away from the center. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

variable {j k : Bool} {g : ℤ} {c : Cell s}

/-- Recover the unwrapped address from the physical origin.
The formula also applies at the immediately adjacent issuer. -/
theorem matchPitch (h : y = o+g*s.B) (base : x-c.addr.val*s.B = o)
    (d : ℤ) (pos : x = y+d*s.B) : c.addr.val = g+d := by
  apply mul_right_cancel₀ (show (s.B:ℤ) ≠ 0 by exact_mod_cast (limits s).2.1.ne')
  rw [add_mul]
  rw [pos,h] at base
  omega

/-- All queried positions have inner addresses. The side
toward the target is never a legitimate end unless already
at the target. -/
theorem sector.inner (h : sector s o y j) (cnt : i ≤ 120)
    (m : belonging A o ((ray s y j).place i) t) :
    innerAddr s (addrAt A ⟨(ray s y j).place i,t⟩) ∧
    (0 < i → ¬endCell (!j) (atCell A ⟨(ray s y j).place i,t⟩).toHead) := by
  obtain ⟨g,d,w,e⟩ := h
  have q := matchPitch (c:=atCell A ⟨(ray s y j).place i,t⟩) d m.1 (i*sign j) rfl
  have l : innerAddr s (addrAt A ⟨(ray s y j).place i,t⟩) := by
    change innerAddr s (atCell A ⟨(ray s y j).place i,t⟩).addr.val
    rw [q]
    cases j <;> simp [innerAddr,sign,center] at w e ⊢ <;> omega
  refine ⟨l,fun done => ?_⟩
  unfold endCell index
  unfold addrAt at l
  rw [Int.emod_eq_of_lt l.1 l.2,q]
  cases j <;> simp [sign,endAddr,innerAddr] at w ⊢ <;> omega

/-- The signed offset of an immediately adjacent donor in
the two possible orientations, including at the first pitch. -/
theorem parent_position (w : A.M.B = s.B) :
    Gap15.near A ((ray s y j).place i) k = y+((i:ℤ)*sign j+sign k)*s.B := by
  unfold Gap15.near
  rw [w]
  cases j <;> cases k <;> simp [Ten.shift,sign,ray] <;> ring

/-- The inward exception at the center is too far away.
Every actual copied member address in the strip increments
the distance to the center. -/
theorem sector.side (h : sector s o y j) (cnt : i ≤ 120)
    (w : A.M.B = s.B) (m : belonging A o (Gap15.near A ((ray s y j).place i) k) t)
    (give : Seventeen.directionOK k
      (atCell A ⟨Gap15.near A ((ray s y j).place i) k,t⟩)) : k = j := by
  obtain ⟨g,d,_,e⟩ := h
  have q := matchPitch (c:=atCell A ⟨Gap15.near A ((ray s y j).place i) k,t⟩)
    d m.1 _ (parent_position w)
  unfold directionOK towards at give
  rw [q] at give
  cases j <;> cases k <;> simp [sign,delta,abs_le] at give e ⊢ <;> omega

/-- Every actual activation in this strip permits only
the selected side. -/
theorem RimTests.fromInside (w : RimTests A o y j a b) (cnt : i ≤ 120)
    (d : Protocol p) (done : t ≤ b)
    (birth : Taken A ((ray s y j).place i) (startRim s a) t o u v k) : k = j := by
  have parent := birth.parent d.table (w.scan cnt done)
  have z := (birth.grant.issued (birth.kept v ⟨le_rfl,birth.latest⟩).2 d.heal).2.2.1
  have e := z.2.2.1
  change directionOK k (p.repair _).toActor.toCell at e
  rw [p.actor] at e
  exact w.geometry.side cnt (w.columns i cnt).width parent e

end
end Gacs.Paper.Seventeen.Locus
