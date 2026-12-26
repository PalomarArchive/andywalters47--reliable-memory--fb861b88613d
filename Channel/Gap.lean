module

public import Channel.Below
public import Cont.Rightarm
public import Cont.Ripens

/-! §21.4. What stands in a short gap between two rows. The rows e and r stand, r-e < 2·Q·B. Then a member cannot stand
between them, and each arm cell there belongs to the right arm of e or to the left arm of r. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {e r y : ℤ} {a N n : ℕ}

/-- Two standing rows with a short gap, on clean ground. -/
structure Gap (j : Stage p d) (e r : ℤ) (a N : ℕ) : Prop where
  wide : 160000000000000000 ≤ j.s.Q
  fit : Ext.clearN j+warmup j ≤ N
  apart : e+(j.s.Q:ℤ)*j.s.B ≤ r
  short : r < e+2*((j.s.Q:ℤ)*j.s.B)
  clean : ∀ z, e-(j.s.Q:ℤ)*j.s.B ≤ z → z ≤ r+(j.s.Q:ℤ)*j.s.B → Clean j z a N
  left : ∀ i, i ≤ N → upright j e (date a i)
  right : ∀ i, i ≤ N → upright j r (date a i)

/-- A member holds the claim of its address. -/
theorem claim_member {t : Time} (m : (j.data y t).kind = .member) :
    ∃ k : ℤ, 0 ≤ k ∧ k < j.s.Q ∧ claim j (y-k*(j.s.B:ℤ)) k t := by
  have key : ∀ z k, pt j z k = y → k = ((j.data y t).repair.addr.val:ℤ) → claim j z k t := by
    intro z k e q
    subst q
    unfold claim
    rw [e]
    exact ⟨m,rfl⟩
  have c := key (y-((j.data y t).repair.addr.val:ℤ)*(j.s.B:ℤ)) _ (by unfold pt; ring) rfl
  have r := claim_range c
  exact ⟨_,r.1,r.2,c⟩

namespace Gap
variable (G : Gap j e r a N)
include G

theorem site (y0 : e+(j.s.Q:ℤ)*j.s.B ≤ y) (y1 : y < r) {i : ℤ} (h : |i| ≤ j.s.Q) : Ext.Site j (pt j y i) a N := by
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have h := abs_le.mp h
  have h1 : i*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right h.2 B0.le
  have h2 : -(j.s.Q:ℤ)*j.s.B ≤ i*j.s.B := mul_le_mul_of_nonneg_right h.1 B0.le
  have C := G.clean (pt j y i) (by unfold pt; linarith) (by unfold pt; linarith)
  have s := ext_site (C.rowsites 0 le_rfl (by have := two_le j; omega))
  rwa [show pt j (pt j y i) 0 = pt j y i by unfold pt; ring] at s

/-- **No member stands in the gap.** -/
theorem no_member (y0 : e+(j.s.Q:ℤ)*j.s.B ≤ y) (y1 : y+(j.s.B:ℤ) ≤ r) (late : Ext.clearN j ≤ n) (nN : n ≤ N) :
    (j.data y (date a n)).kind ≠ .member := by
  intro m
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  obtain ⟨k,k0,kQ,c⟩ := claim_member m
  have k1 : k*(j.s.B:ℤ) ≤ ((j.s.Q:ℤ)-1)*j.s.B := mul_le_mul_of_nonneg_right (by omega) B0.le
  have k2 : 0 ≤ k*(j.s.B:ℤ) := mul_nonneg k0 B0.le
  have := G.apart
  have := G.short
  rcases lt_or_ge (y-k*(j.s.B:ℤ)) (e+(j.s.Q:ℤ)*j.s.B) with q|q
  · have eq := Ext.no_claim_beside (fun z l u => G.clean z (by linarith) (by linarith)) G.wide G.left (by linarith) q late nN G.fit c
    linarith
  · have eq := Ext.no_claim_beside (fun z l u => G.clean z (by linarith) (by linarith)) G.wide G.right (by linarith) (by linarith) late nN G.fit c
    linarith

/-- **Right arms in the gap belong to e**, left arms to r. -/
theorem arm_left (y0 : e+(j.s.Q:ℤ)*j.s.B ≤ y) (y1 : y < r) (late : Ext.clearN j ≤ n) (nN : n ≤ N) (w : Ext.wing j y true (date a n)) :
    ∃ i : ℤ, 0 ≤ i ∧ i < j.s.Q ∧ y = pt j (e+(j.s.Q:ℤ)*j.s.B) i ∧ ((j.data y (date a n)).repair.addr.val:ℤ) = i+j.s.Q := by
  have := G.apart
  have := G.short
  have s1 : sign true = 1 := rfl
  have h := Ext.arm_of_row (D := true) (fun i h => G.site y0 y1 h) (fun z l u => G.clean z (by linarith) (by linarith)) G.wide G.left
    (by rw [s1]; linarith) (by rw [s1]; linarith) late nN G.fit w
  rw [s1] at h
  simpa only [one_mul] using h

theorem arm_right (y0 : e+(j.s.Q:ℤ)*j.s.B ≤ y) (y1 : y < r) (late : Ext.clearN j ≤ n) (nN : n ≤ N) (w : Ext.wing j y false (date a n)) :
    ∃ i : ℤ, 0 ≤ i ∧ i < j.s.Q ∧ y = pt j (r-(j.s.Q:ℤ)*j.s.B) i ∧ ((j.data y (date a n)).repair.addr.val:ℤ) = i-j.s.Q := by
  have := G.apart
  have := G.short
  have s1 : sign false = -1 := rfl
  have h := Ext.arm_of_row (D := false) (fun i h => G.site y0 y1 h) (fun z l u => G.clean z (by linarith) (by linarith)) G.wide G.right
    (by rw [s1]; linarith) (by rw [s1]; linarith) late nN G.fit w
  rw [s1] at h
  obtain ⟨i,i0,iQ,yi,ad⟩ := h
  exact ⟨i,i0,iQ,by rw [yi]; unfold pt; ring,by rw [ad]; ring⟩

/-- **The kinds in the gap.** Weaker than a channel cell to the right, or an arm cell of one of the two rows. -/
theorem kinds (y0 : e+(j.s.Q:ℤ)*j.s.B ≤ y) (y1 : y+(j.s.B:ℤ) ≤ r) (late : Ext.clearN j ≤ n) (nN : n ≤ N) :
    (j.data y (date a n)).kind.strength < (Kind.channel false).strength ∨ Ext.wing j y true (date a n) ∨ Ext.wing j y false (date a n) := by
  have m := G.no_member y0 y1 late nN
  unfold Ext.wing
  generalize (j.data y (date a n)).kind = K at m ⊢
  cases K with
  | member => exact absurd rfl m
  | growth b => cases b <;> simp [Kind.extension]
  | channel b => cases b <;> simp [Kind.extension]
  | _ => left; decide

end Gap
end
end Gacs.Paper.SteadyBirth
