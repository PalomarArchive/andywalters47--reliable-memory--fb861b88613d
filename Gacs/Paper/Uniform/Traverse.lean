module

public import Gacs.Paper.Uniform.Token

/-! I → Nine.computes. Charge a pass by all s−1 interior cells
including padding. Control and work may be arbitrary finite alphabets,
but they are fixed throughout the tower. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Scan
open Nine
variable {σ γ : Type} (g : Scan σ γ)

def site (s : ℕ) (d : Bool) (k : ℕ) : ℤ := if d then (s:ℤ)-(k+1) else k+1

theorem location (s : ℕ) (d : Bool) {k : ℕ} (i : k < s-1) : inner s (site s d k) := by
  unfold inner site
  split <;> omega

def empty : Page γ := ⟨fun _ => .star,fun _ => g.blank⟩

def launch (s : ℕ) (d : Bool) (z : σ) : Cursor σ := ⟨site s d 0,d,z⟩

variable (p : Bits) (s : ℕ) (d : Bool) (z : σ) (a : Page γ)

/-- The standard initialization needs one update to launch
the first sweep. Exactly one interior cell sees the left wall. -/
theorem start_row :
    evolve g.localRule (setup (g.store.width+1) (Nine.letters p) s) 1 =
    g.draw p s g.empty (launch s false g.start) := by
  funext x
  by_cases i : 0 < x ∧ x < s
  · have e : setup (g.store.width+1) (Nine.letters p) s (x-1) 0 = .delimiter ↔ x = 1 := by
      change (if 0 < x-1 ∧ x-1 < s then initialized _ (sourceAt p (x-1)) else wall _) 0 =
        .delimiter ↔ _
      split
      · simp only [initialized,Fin.val_zero,ite_true,source_ne,false_iff]; omega
      exact iff_of_true rfl (by omega)
    rw [evolve,nextRow,triple,g.interior_at p s _ _ i,localRule]
    have t : setup (g.store.width+1) (Nine.letters p) s x =
        initialized _ (sourceAt p x) := ite_eq_left i
    simp only [evolve,e,t,initialized,stamp,launch,empty,site]
    simp [source_ne,Nat.mod_eq_of_lt (show 2 < g.store.width+1+2 by omega)]
  · simp only [draw,ite_eq_right i,evolve,nextRow,triple,setup]
    exact g.lawful.delimiter _ _ _ (fun _ => rfl)

/-- The state entering site k of the oriented traversal. -/
def carry : ℕ → σ
  | 0 => z
  | k+1 => (g.visit d (carry k) (sourceAt p (site s d k)) (a.work (site s d k))).next

def cursor (k : ℕ) : Cursor σ := ⟨site s d k,d,g.carry p s d z a k⟩
def item (k : ℕ) := g.act p a (g.cursor p s d z a k)

def before : ℕ → Page γ
  | 0 => a
  | k+1 => g.applyTo p (before k) (g.cursor p s d z a k)

def pass := g.before p s d z a (s-1)
def finish := g.turn d (g.carry p s d z a (s-1))

private theorem different {i j : ℕ} (h : i ≠ j) : site s d i ≠ site s d j := by
  unfold site
  split <;> omega

/-- An upcoming position is still in its original state. -/
theorem fresh {i k : ℕ} (e : k ≤ i) :
    (g.before p s d z a k).work (site s d i) = a.work (site s d i) ∧
    (g.before p s d z a k).out (site s d i) = a.out (site s d i) := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have h := different s d (show i ≠ k by omega)
    simp only [before,applyTo,cursor,Function.update_of_ne h]
    exact ih (by omega)

/-- Once the scan leaves a position the result of the visit
remains there through the end of this traversal. -/
theorem visited {i k : ℕ} (e : i < k) :
    (g.before p s d z a k).work (site s d i) = (g.item p s d z a i).work ∧
    (g.before p s d z a k).out (site s d i) =
      keep (a.out (site s d i)) (g.item p s d z a i).answer := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with rfl|h
    · obtain ⟨l,r⟩ := g.fresh p s d z a (le_refl i)
      simp only [before,applyTo,cursor,Function.update_self,item,act,r,l,and_self]
    have u := different s d h.ne
    simp only [before,applyTo,cursor,Function.update_of_ne u]
    exact ih h

/-- Each step except the last moves the state one position. -/
theorem midway {k : ℕ} (h : k < s-1) :
    evolve g.localRule (g.draw p s a (launch s d z)) k =
    g.draw p s (g.before p s d z a k) (g.cursor p s d z a k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have u := g.fresh p s d z a (le_refl k)
    have j := location s d h
    have m : destination d (site s d k) = site s d (k+1) := by
      cases d <;> simp [destination,site] ; omega
    rw [evolve,ih (by omega),g.physical p s _ _ (location s d (by omega)),before]
    congr 1
    simp only [shift,cursor,m,ite_eq_left (show 0 < site s d (k+1) ∧ site s d (k+1) < s from j),
      act,u.1,carry]

/-- The head reflects, ready for another traversal, after
exactly s−1 physical steps from launch. -/
theorem traverse (h : 2 ≤ s) :
    evolve g.localRule (g.draw p s a (launch s d z)) (s-1) =
    g.draw p s (g.pass p s d z a) (launch s (!d) (g.finish p s d z a)) := by
  let k := s-2
  have l : s-1 = k+1 := by unfold k; omega
  have e : site s d k = site s (!d) 0 := by
    cases d <;> simp [k,site] <;> omega
  have n : ¬(0 < destination d (site s d k) ∧ destination d (site s d k) < s) := by
    cases d <;> simp [k,destination,site] <;> omega
  have u := g.fresh p s d z a (le_refl k)
  unfold pass finish
  rw [l,evolve,g.midway p s d z a (by omega),g.physical p s _ _ (location s d (by omega)),before]
  congr 1
  simp only [shift,cursor,ite_eq_right n,act,u.1,carry,launch,← e]

end Gacs.Paper.Uniform.Scan
