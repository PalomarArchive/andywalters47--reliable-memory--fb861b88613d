module

public import Gacs.Paper.S17.TipPeriod

/-! §17.2. Keep the joined edge on the two final observation dwells after the charged meeting. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}

/-- If the physical worksite reads are available through the
observation interval, the first contact uses only the prefix
needed to pay the actual heights. The rest follows from glue. -/
theorem seam_window {M : Ten.Rob S D} {h : History ℤ S}
    {v w : Beam s} {l H L n m : ℕ} (site : Worksite v w M h l H n)
    (q : Anchorage v w) (g : atFace v w L n)
    (left : 2*v.d*(4*H) ≤ m) (right : 2*w.d*(4*H) ≤ m)
    (mn : m ≤ n) : joinedAt v w m := by
  have r : Worksite v w M h l H m := ⟨site.period,site.faces,site.opposed,
    site.phase,site.fault,fun _ h => site.meet _ (h.trans mn),
    fun _ h => site.reads _ (h.trans_le mn),left,right⟩
  have old := log_of_worksite r
  obtain ⟨k,d,z,e⟩ := first_contact old q left right
  obtain ⟨f,t⟩ := sign_before old d z
  have y := join_order g.left g.right (d.trans_le mn) f e
  have u := join_order g.right (by rw [Bool.not_not];exact g.left)
    (d.trans_le mn) t (reverse_link e)
  exact adjacent (site.meet m mn) (represents_line v m 0) (represents_line w m 0)
    (after_meeting y u m d mn)

/-- In a 170-dwell worksite the number of directed front links
is integral, so both original payments fit the first 168 dwells. -/
theorem seam_spare {H d : ℕ} (pay : 2*d*(4*H) ≤ 170*H) :
    2*d*(4*H) ≤ 168*H := by
  rw [←mul_assoc] at pay ⊢
  by_cases h : H=0
  · simp [h]
  have p := Nat.le_of_mul_le_mul_right pay (Nat.pos_of_ne_zero h)
  exact Nat.mul_le_mul_right H (by omega)

/-- The complete coupled pair uses its original correction
writes and only needs a surviving matched edge at the end.
Every integer date in the terminal two dwells is joined. -/
theorem seam_dates {M : Ten.Rob S D} {h : History ℤ S}
    {c : ℕ → ℕ → Cell s} {l H L m i : ℕ}
    (b : brokenEdge c M h l H L (170*H) i)
    (lo : 168*H ≤ m) (hi : m ≤ 170*H) :
    siblings (c m i) (c m (i+1)) true := by
  obtain ⟨v,w,site,⟨q⟩,g,read⟩ := b
  have j := seam_window site q g ((seam_spare site.enough.1).trans lo)
    ((seam_spare site.enough.2).trans lo) hi
  unfold joinedAt at j
  rcases read m hi with ⟨p,q,z⟩|⟨p,q,z⟩
  · rw [q,z,←p]
    exact j
  rw [q,z]
  rw [p] at j
  exact swap _ _ _ j

end
end Gacs.Paper.Seventeen
