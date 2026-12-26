module

public import Gacs.Paper.S17.Colony

/-! Lemma 17.2 → §20.2. Charge retries against actual
first losses of the originally exposed positions. Other
members can disappear and return many times. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ}
    {a b d t : Time} {W : Finset ℕ}

def holdsMember (A : Scene s S D) (x : ℤ) (i : ℕ) (a b : Time) :=
  ∀ u, a ≤ u → u ≤ b → member A (baseAt A x i) u

def stock (A : Scene s S D) (x : ℤ) (W : Finset ℕ) (a b : Time) :=
  W.filter (fun i => holdsMember A x i a b)

/-- An undisturbed stock interval forbids first losses of the
listed old members. It does not impose any restriction on new
grants or the loss of a previously replaced cell. -/
def unspent (A : Scene s S D) (x : ℤ) (W : Finset ℕ) (a b t : Time) :=
  ∀ i ∈ W, holdsMember A x i a b → holdsMember A x i a t

/-- First losses cannot be reversed even by a perfect replacement. -/
theorem stock_order (A : Scene s S D) (x : ℤ) (W : Finset ℕ)
    (a : Time) (l : b ≤ t) : stock A x W a t ⊆ stock A x W a b := by
  intro i h
  obtain ⟨m,p⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨m,fun u k j => p u k (j.trans l)⟩

/-- A failed interval costs a distinct position, even when
several sites disappear together. -/
theorem spend_site (l : b ≤ t) (g : ¬unspent A x W a b t) :
    (stock A x W a t).card < (stock A x W a b).card := by
  refine Finset.card_lt_card ⟨stock_order _ _ _ _ l,?_⟩
  exact fun h => g fun i m p => (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨m,p⟩))).2

def attempt (A : Scene s S D) (a : Time) (n : ℕ) :=
  a+(n:Time)*(95000*A.M.P.upper)

/-- The next attempt starts exactly at this one's end. -/
theorem next_attempt (A : Scene s S D) (a : Time) (n : ℕ) :
    attempt A a (n+1) = attempt A a n + 95000*A.M.P.upper := by
  simp only [attempt,Nat.cast_succ]
  ring

/-- If the first n windows all lose an old site, at least n
of the original sites are gone for good as old sites. -/
theorem stock_bound (n : ℕ)
    (g : ∀ k, k < n → ¬unspent A x W a (attempt A a k) (attempt A a (k+1))) :
    (stock A x W a (attempt A a n)).card + n ≤ W.card := by
  induction n with
  | zero => exact Finset.card_le_card (Finset.filter_subset _ _)
  | succ n ih =>
    have e := ih (fun k h => g k (by omega))
    have h := spend_site (show attempt A a n ≤ attempt A a (n+1) from
      by rw [next_attempt]; exact le_self_add) (g n (by omega))
    omega

/-- With at most Δ positions at risk, one of the first 22
successive windows has no further first loss of an old position. -/
theorem find_attempt (A : Scene s S D) (x : ℤ) (a : Time) (w : W.card ≤ delta) :
    ∃ n : ℕ, n ≤ delta ∧ unspent A x W a (attempt A a n) (attempt A a (n+1)) := by
  by_contra! h
  have e := stock_bound (A:=A) (x:=x) (a:=a) (W:=W) (delta+1)
    (fun k p => h k (Nat.le_of_lt_succ p))
  omega

def expiry (A : Scene s S D) (a : Time) := a+2095700*A.M.P.upper

/-- Even at the latest possible attempt the total charge
is 2,095,700 upper periods after the disturbance. -/
theorem attempt_end (A : Scene s S D) (a : Time) {n : ℕ} (l : n ≤ delta) :
    attempt A (purged A a) (n+1) ≤ expiry A a := by
  have p : ((n+1:ℕ):Time) ≤ 22 := by
    exact_mod_cast (show n+1 ≤ 22 from Nat.succ_le_succ l)
  unfold attempt
  have h := add_le_add_right (mul_le_mul_of_nonneg_right p
    (zero_le : (0:Time) ≤ 95000*A.M.P.upper)) (purged A a)
  exact h.trans_eq (by unfold expiry purged; ring)

/-- A passive waiting timer with 3,200,000 calls covers all
retries and the first partial dwell at speed ratio at most 3/2. -/
theorem waiting_all (A : Scene s S D) (a : Time)
    (ratio : 2*A.M.P.upper ≤ 3*A.M.P.lower) :
    expiry A a+A.M.P.lower < a+3200000*A.M.P.lower := by
  unfold expiry
  rw [add_assoc]
  apply add_lt_add_right
  calc
    _ = 1047850*(2*A.M.P.upper)+A.M.P.lower := by ring
    _ ≤ 1047850*(3*A.M.P.lower)+A.M.P.lower :=
      add_le_add_left (mul_le_mul_of_nonneg_left ratio zero_le) _
    _ = 3143551*A.M.P.lower := by ring
    _ < _ := mul_lt_mul_of_pos_right (by norm_num) A.M.P.pos

end
end Gacs.Paper.Seventeen
