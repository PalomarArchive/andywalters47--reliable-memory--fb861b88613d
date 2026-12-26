module

public import Gacs.Paper.S17.RidgeAim

/-! §17.2. Convert the first-contact hypothesis into permissions for all earlier orders. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}
namespace Seam
open Locus
variable {X Y : ℕ → Marked s} {a b : ℕ → ℤ} {r : Bool} {k n i l N : ℕ}

/-- Every earlier physical meeting is still a link of the chosen lifts. -/
def track (X Y : ℕ → Marked s) (a b : ℕ → ℤ) (r : Bool) (n : ℕ) :=
  ∀ i k, i ≤ k → k ≤ n → siblings (X i).toCell (Y i).toCell r →
    linked (levels X a k) (levels Y b k)

/-- The physical contact relation can be read in either direction. -/
theorem track.rev (h : track X Y a b r n) : track Y X b a (!r) n := by
  intro i k m d contact
  have z := Thirteen.swap _ _ _ contact
  rw [Bool.not_not] at z
  exact reverse_link (h i k m d z)

/-- Tracking physical meetings also tracks all lifted meetings, since
a lifted unit edge already certifies siblinghood in the physical state. -/
theorem track.keeps (w : track X Y a b r n) (h : Heard X Y a b r 2 N)
    (d : n ≤ N) : steady (levels X a) (levels Y b) n := by
  intro i k m v near
  have z := m.trans (v.trans d)
  exact w i k m v (adjacent (h.neighbors _ z) (h.lifted _ z).1 (h.lifted _ z).2 near)

variable {α β : ℤ}

/-- The clock sample for a moving writer either predates every meeting
or is linked in the retained lifts. In the first case it must be marked. -/
theorem support (w : track X Y (unroll X α) (unroll Y β) r n)
    (f : CheckedColumn X Y r 2 N) (warm : warms X Y r N) (v : k ≤ n) (d : k < N)
    (move : liftedLevel X α (k+1) ≠ liftedLevel X α k)
    (h : i ≤ k) (due : k ≤ i+2) (held : ∀ u, i ≤ u → u ≤ k → X u = X i ∧ unroll X α u = unroll X α i) :
    ¬linked (liftedLevel X α i) (liftedLevel Y β i) → hadMark X i := by
  intro cold
  have change : (X (k+1)).age ≠ (X k).age := by
    intro e
    apply move
    unfold liftedLevel levels height centerDist
    rw [f.fixed k d,unroll,e,(offset_zero _ _).mpr rfl,add_zero]
  exact warm k d change i h due (fun j l t => (held j l t).1)
    (fun j l seen => cold (w j i l (h.trans v) seen))

/-- Every completed nontrivial write belongs to the ledger. -/
theorem history (w : track X Y (unroll X α) (unroll Y β) r n)
    (h : Heard X Y (unroll X α) (unroll Y β) r 2 N)
    (f : CheckedColumn X Y r 2 N) (warm : warms X Y r N) (v : n ≤ N) :
    acts (liftedLevel X α) (liftedLevel Y β) (negative X) (negative Y) (hadMark X) 2 n := by
  intro k past move
  have d := past.trans_le v
  obtain ⟨i,l,a,b,c,m⟩ := h.writes k d move
  exact ⟨i,as_tilt h d l a b c m (support w f warm past.le d move l a b)⟩

/-- At a meeting all nontrivial writes completing now are aimed at
the observed peer, even if they were sampled before the first meeting. -/
theorem active (w : track X Y (unroll X α) (unroll Y β) r n)
    (h : Heard X Y (unroll X α) (unroll Y β) r 2 N)
    (g : Heard Y X (unroll Y β) (unroll X α) (!r) 2 N)
    (f : CheckedColumn X Y r 2 N) (f' : CheckedColumn Y X (!r) 2 N)
    (warm : warms X Y r N) (d : n < N)
    (present : linked (liftedLevel X α n) (liftedLevel Y β n)) :
    current (liftedLevel X α) (liftedLevel Y β) (negative X) (negative Y) (hadMark X) 2 n := by
  intro move
  obtain ⟨i,l,a,b,c,m⟩ := h.writes n d move
  have p := support w f warm le_rfl d move l a b
  exact ⟨i,as_tilt h d l a b c m p,
    points_to h d l a b c m p (close_before h g f f' d l a present)⟩

end Seam

end
end Gacs.Paper.Seventeen
