module

public import Cont.Reopen
public import Cont.Body

/-! **A real dry row is soon a cohort for a long time, or it is bare for good.** Retirements on its two exit sites are
allowed: two of them on one site are at least Q-3 upper dwells apart. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m v v' : ℕ}


/-- The numbers of the long window. -/
theorem seek_sums {q h N S V A B b m : ℕ} (H0 : 0 < h) (hA : A = 95700000000) (hB : B = 709000000) (hm : m = 95700000001)
    (hb : b = 709000001) (wide : 160000000000000000 ≤ q) (long : 98000000000*(q*h) ≤ N) (hS : 4*S ≤ q*h)
    (hV : V = 221*(3200007*h+4*h+2+(6000*h+4*h+2))) :
    4*h+1+A*(q*h)+3*((S+h)+B*(q*h))+(S+h) ≤ N ∧ 0 < (q-3)*h ∧ A*(q*h)+2*h+1 ≤ m*((q-3)*h) ∧
      (135*q+181+4320*m)*V < A*(q*h) ∧ B*(q*h)+2*h+1 ≤ b*((q-3)*h) ∧ (q+Erosion.price 10 (12*b))*V+1 < B*(q*h) ∧
      8640*V ≤ (q-3)*h ∧ 3*(11504*V+2+2*h+(S+h)) < (q-3)*h ∧ 50*h+(4*h+1+A*(q*h)+3*((S+h)+B*(q*h))+h) ≤ 98000000000*(q*h) := by
  have x1 := Nat.mul_le_mul_right h wide
  have x2 : (q-3)*h+3*h = q*h := by rw [← Nat.add_mul]; congr 1; omega
  have V1 : V ≤ 708530199*h := by omega
  have cost (c e : ℕ) : (e*q+c)*V ≤ e*708530199*(q*h)+c*708530199*h :=
    (Nat.mul_le_mul_left _ V1).trans (le_of_eq (by ring))
  have c1 := cost (181+4320*m) 135
  have c2 := cost (Erosion.price 10 (12*b)) 1
  have p1 : Erosion.price 10 (12*b) = 1432+4320*b := by unfold Erosion.price; ring
  rw [p1] at c2 ⊢
  rw [Nat.one_mul] at c2
  rw [← Nat.add_assoc] at c1
  subst hA hB hm hb
  generalize q*h = x at *
  generalize (q-3)*h = y at *
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

namespace Window
variable (W : Window j z a (warmup j+N))
include W

/-- Two retirements of a site are Q-3 upper dwells apart. -/
theorem spaced (q4 : 4 ≤ j.s.Q) (v0 : 0 < v) (vN : v' ≤ N) (h : cutAt j z k a N v) (h' : cutAt j z k a N v') (lt : v < v') :
    v+(j.s.Q-3)*highN j.s ≤ v' := by
  obtain ⟨_,r,_,_,off⟩ := h.resolve_left (by omega)
  obtain ⟨_,r',C',re',off'⟩ := h'.resolve_left (by omega)
  by_contra! near
  exact W.quiet_of (L := j.s.Q-3) (m := warmup j+v) (n := warmup j+v') (by omega) (fun q => off q.1) (by omega)
    (by omega) r' (warmup j+v') (by omega) (by omega) C' off' re'

/-- The length of the search. -/
def seekN (j : Stage p d) : ℕ := 98000000000*(j.s.Q*highN j.s)

/-- **Whole for a long window, or bare for good.** -/
theorem long_or_bare (wide : 160000000000000000 ≤ j.s.Q) (long : seekN j ≤ N) {S : ℕ} (hS : 4*S ≤ j.s.Q*highN j.s) :
    ∃ n, warmup j ≤ n ∧ n ≤ seekN j ∧ n+S ≤ warmup j+N ∧
      ((∀ m, n ≤ m → m ≤ n+S → whole j z a m) ∨ ∀ m, n ≤ m → m ≤ warmup j+N → bare j z (date a m)) := by
  have H0 := highN_pos j
  have wu : warmup j = 50*highN j.s := rfl
  unfold seekN at *
  obtain ⟨V,hV⟩ : ∃ V, V = 221*(3200007*highN j.s+4*highN j.s+2+(6000*highN j.s+4*highN j.s+2)) := ⟨_,rfl⟩
  obtain ⟨A,hA⟩ : ∃ A, A = 95700000000 := ⟨_,rfl⟩
  obtain ⟨B,hB⟩ : ∃ B, B = 709000000 := ⟨_,rfl⟩
  obtain ⟨m,hm⟩ : ∃ m, m = 95700000001 := ⟨_,rfl⟩
  obtain ⟨b,hb⟩ : ∃ b, b = 709000001 := ⟨_,rfl⟩
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9⟩ := seek_sums H0 hA hB hm hb wide long hS hV
  obtain ⟨n,n1,n2,h⟩ := Erosion.Life.long_window (l := W.lawful) (S := 4*highN j.s+1) (K := A*(j.s.Q*highN j.s))
    (P := (j.s.Q-3)*highN j.s) (W := S+highN j.s) (B := B*(j.s.Q*highN j.s)) (m := m) (b₀ := b)
    (by omega) hV (by omega) e1 e2 (fun _ v v' x y a b c => W.spaced (by omega) x y a b c)
    e3 (by rw [Int.toNat_natCast]; exact e4) e5 (by rw [Int.toNat_natCast]; exact e6) e7 e8
  refine ⟨warmup j+(n+highN j.s),by omega,by omega,by omega,h.imp (fun h m x y => ?_) fun h m x y i => ?_⟩
  · obtain ⟨m,rfl⟩ : ∃ q, m = warmup j+q := ⟨m-warmup j,by omega⟩
    exact fun i i0 iQ => Erosion.Life.full_touch (l := W.lawful) (m := m) (by omega) (by omega)
      (fun r a b => h r (by omega) (by omega)) i i0 iQ
  · obtain ⟨m,rfl⟩ : ∃ q, m = warmup j+q := ⟨m-warmup j,by omega⟩
    exact fun o => Erosion.Life.empty_on (l := W.lawful) (n := n) (m := m) (by omega) h (by omega) (by omega) i (.inl o)

end Window
end
end Gacs.Paper.SteadyBirth
