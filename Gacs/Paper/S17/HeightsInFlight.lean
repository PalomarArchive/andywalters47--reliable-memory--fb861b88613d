module

public import Gacs.Paper.Gap15.WarmGlue

/-! §14.23 → §16.4. A signed repair retains its direction through a second delayed motion. This is needed before a 14.22 discharge can let a repaired edge start a fresh arm. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

open Gacs.Paper.Seventeen
variable {x y : ℕ → ℤ} {X Y : ℕ → Bool} {r l n k : ℕ}

/-- Record only signed adjustments during a short clock interval.
The times are old observations and their eventual writes. -/
structure Swing (x y : ℕ → ℤ) (X Y : ℕ → Bool) (r t : ℕ) : Prop where
  read : r ≤ t
  still : ∀ i, r ≤ i → i ≤ t → x i = x r ∧ X i = X r
  up : x (t+1) = x t + (if X r then 2 else -2)
  aim : if X r then x r < y r else y r < x r
  signs : linked (x r) (y r) → X r = Y r

/-- If two signed repairs complete on a linked pair and
their observation intervals overlap, the later observer saw
that link already. The signs of the two writes must agree. -/
theorem Swing.agree {u : ℕ} (p : Swing x y X Y r n) (q : Swing y x Y X l k)
    (lo : r ≤ u) (hi : u ≤ n) (fromY : l ≤ u) (endY : u ≤ k)
    (near : linked (x u) (y u)) : X r = Y l := by
  obtain ⟨hx,_⟩ := p.still u lo hi
  obtain ⟨hy,_⟩ := q.still u fromY endY
  rw [hx,hy] at near
  rcases le_total r l with h|h
  · obtain ⟨x₀,sgn⟩ := p.still l h (fromY.trans hi)
    exact sgn.symm.trans (q.signs (by rw [x₀]; exact reverse_link near)).symm
  obtain ⟨y₀,sgn⟩ := q.still r h (lo.trans endY)
  exact (p.signs (by rw [y₀]; exact near)).trans sgn

/-- During a pending move an intervening repair by the
neighbor cannot move from one side of the mover to the other.
The integer heights never coincide at adjacent pitches. -/
theorem Swing.keep (p : Swing x y X Y r n)
    (different : ∀ i, r ≤ i → i ≤ n → x i ≠ y i)
    (moves : ∀ i, r ≤ i → i < n → y (i+1) ≠ y i → ∃ l, Swing y x Y X l i) :
    if X r then x n < y n else y n < x n := by
  have maintain (i : ℕ) (first : r ≤ i) (last : i ≤ n) :
      if X r then x i < y i else y i < x i := by
    induction i,first using Nat.le_induction with
    | base => exact p.aim
    | succ i g ih =>
      have back := Nat.le_of_succ_le last
      have held : x (i+1) = x i :=
        (p.still (i+1) (Nat.le_succ_of_le g) last).1.trans (p.still i g back).1.symm
      have old := ih back
      have diff := different (i+1) (Nat.le_succ_of_le g) last
      rw [held] at diff ⊢
      by_cases same : y (i+1) = y i
      · rwa [same]
      obtain ⟨a,q⟩ := moves i g last same
      have eq := p.agree q g back q.read le_rfl
      have jump := q.up
      unfold linked at eq
      by_cases h : X r = Y a
      · rw [←h] at jump
        split_ifs at jump old ⊢ <;> omega
      have bad := mt eq h
      split_ifs at jump old ⊢ <;> omega
  exact maintain n p.read le_rfl

/-- Having reached a link, all simultaneous signed writes
preserve it even if earlier observations were not linked.
Only intervening motions must also be signed. -/
theorem joined_swing (near : linked (x n) (y n)) (distinct : ∀ i, i ≤ n → x i ≠ y i)
    (mx : ∀ i, k ≤ i → i ≤ n → x (i+1) ≠ x i → ∃ r, Swing x y X Y r i)
    (my : ∀ i, k ≤ i → i ≤ n → y (i+1) ≠ y i → ∃ r, Swing y x Y X r i)
    (left : x (n+1) ≠ x n → ∃ r, k ≤ r ∧ Swing x y X Y r n)
    (right : y (n+1) ≠ y n → ∃ r, k ≤ r ∧ Swing y x Y X r n) :
    linked (x (n+1)) (y (n+1)) := by
  by_cases a : x (n+1) = x n
  · rw [a]
    by_cases b : y (n+1) = y n
    · rwa [b]
    obtain ⟨l,h,q⟩ := right b
    have w := q.keep (fun i _ t => (distinct i t).symm)
      (fun i d z => mx i (h.trans d) z.le)
    rw [q.up]
    unfold linked at near ⊢
    clear * - w near
    split_ifs at w ⊢ <;> omega
  obtain ⟨r,h,p⟩ := left a
  by_cases b : y (n+1) = y n
  · have w := p.keep (fun i _ t => distinct i t)
      (fun i d z => my i (h.trans d) z.le)
    rw [b,p.up]
    unfold linked at near ⊢
    clear * - w near
    split_ifs at w ⊢ <;> omega
  obtain ⟨l,_,q⟩ := right b
  have same := p.agree q p.read le_rfl q.read le_rfl near
  rw [p.up,q.up,same]
  unfold linked at near ⊢
  clear * - near
  omega

end
end Gacs.Paper.Seventeen.Locus
