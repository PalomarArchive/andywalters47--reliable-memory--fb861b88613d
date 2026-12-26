module

public import Gacs.Paper.S17.Carry

/-! Lemma 17.2(4) for §20.2. Recover the actual first contact
and its two directed marks, using only the service and old
endpoints of the two retained shoulders. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {v w : Beam s} {k n L T : ℕ}

def faceCell (v : Beam s) (t : ℕ) := v.cell t 0
def faceAge (v : Beam s) (t : ℕ) := timeAt v t 0
def faceLevel (v : Beam s) := levels (faceCell v) (faceAge v)

/-- Before contact the sign of the mismatch points the two
frozen faces in opposite directions. -/
theorem sign_before (h : Logs v w T n) (d : k < n) (a : pending v w k) :
    oriented (faceCell v) (faceCell w) (faceAge v) (faceAge w) k ∧
    oriented (faceCell w) (faceCell v) (faceAge w) (faceAge v) k := by
  obtain ⟨e,f,g⟩ := log_invariant h d a
  have c := (e.1 k le_rfl).2.1 0 (Nat.zero_le _)
  have t := (f.1 k le_rfl).2.1 0 (Nat.zero_le _)
  refine ⟨⟨has_sign c.1,?_⟩,has_sign t.1,?_⟩ <;>
    simp only [levels,faceAge,faceCell,c.2,t.2] <;>
    unfold line potential signed at g <;> rw [h.opposed] at g <;>
    cases p : v.rise <;> simp [h.opposed,p] at g ⊢ <;> omega

/-- No modular alias can cause an early spurious first contact.
A crossing uses at most one signed age step per endpoint. -/
theorem short_at_contact (h : Logs v w T n) (d : k < n) (a : pending v w k)
    (m : joinedAt v w (k+1)) : linked (faceLevel v (k+1)) (faceLevel w (k+1)) := by
  obtain ⟨e,f,g⟩ := log_invariant h d a
  obtain ⟨p,q⟩ := h.call k d a
  have x := continuing e p 0 (Nat.zero_le _)
  have y := continuing f q 0 (Nat.zero_le _)
  have c := e.2 0 k (Nat.zero_le _) le_rfl 0 (Nat.zero_le _)
  have b := f.2 0 k (Nat.zero_le _) le_rfl 0 (Nat.zero_le _)
  have l := h.first
  have z := (bound (line v k) v.d ((effective v w).service k) 0)
  have j := (bound (line w k) w.d ((effective w v).service k) 0)
  have edge : -(s.U:ℤ)+2 ≤ line v (k+1) 0 + line w (k+1) 0 ∧
      line v (k+1) 0 + line w (k+1) 0 ≤ 1 := by omega
  have u := neighbours (h.meet (k+1) d)
  have l₀ := Fifteen.long_age s
  apply joined_height (h.meet (k+1) d) (represents_line v _ 0) (represents_line w _ 0)
    _ _ m <;> unfold line potential signed height at edge <;> rw [h.opposed] at edge <;>
    cases r : v.rise <;> simp [r] at edge <;> omega

/-- The prior legal colony supplies a first actual switch from
the marked discrepancy to a unit height edge before the deadline. -/
theorem first_contact (h : Logs v w T n) (g : Anchorage v w)
    (d : 2*v.d*T ≤ n) (e : 2*w.d*T ≤ n) :
    ∃ k, k < n ∧ pending v w k ∧ linked (faceLevel v (k+1)) (faceLevel w (k+1)) := by
  have f : ∃ k, k ≤ n ∧ joinedAt v w k := by
    obtain ⟨t,m,z⟩ := suture h g d e
    exact ⟨t,m,z.1⟩
  obtain ⟨l,m⟩ := Nat.find_spec f
  have init : ¬joinedAt v w 0 := by
    apply open_seam (h.meet 0 (Nat.zero_le _))
    unfold fracture
    rw [seam_jump (h.meet 0 (Nat.zero_le _)) h.opposed h.first h.gap]
    have := h.gap
    omega
  have z : 0 < Nat.find f := Nat.pos_of_ne_zero (fun a => init (a ▸ m))
  let k := Nat.find f - 1
  have y : k + 1 = Nat.find f := by unfold k; omega
  have a : pending v w k := by
    intro i d₀ t
    have q := Nat.find_min' f (show i ≤ n ∧ joinedAt v w i from ⟨by omega,t⟩)
    omega
  exact ⟨k,by omega,a,short_at_contact h (by omega) a (by rwa [y])⟩

end
end Gacs.Paper.Seventeen
