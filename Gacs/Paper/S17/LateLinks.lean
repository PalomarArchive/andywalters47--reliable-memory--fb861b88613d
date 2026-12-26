module

public import Gacs.Paper.S17.RephaseRead

/-! §14.23 → §16.4. In a short loss of member contact at least one actual cold age write is necessary even with motions already pending at first contact. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

open Gacs.Paper.Seventeen
variable {X Y : ℕ → Marked s} {D₀ : ℕ → Time} {m n k : ℕ}
    {α β : ℤ} {r : Bool} {H : Time}

/-- Every actual change in a last-dwell interval is marked.
The contraposition will produce an ordinary write. -/
def only_sync (X : ℕ → Marked s) (D₀ : ℕ → Time) (H : Time) (n : ℕ) :=
  ∀ i, i ≤ n → D₀ (n+1) < D₀ (i+1)+H → (X (i+1)).age ≠ (X i).age → hadMark X i

/-- Position all signed swings in the true observed interval.
The bound of four combined jumps uses two intervening
observations, each skipping at most two switches. -/
theorem invite (a : Warm X Y r D₀ H (n+1)) (p : represents (X 0).toCell α)
    (q : represents (Y 0).toCell β)
    (scale : ∀ i, i ≤ n → n ≤ i+4 → |unroll Y β i - unroll X α i| ≤ 9)
    (late : D₀ 0 + 2*H ≤ D₀ (n+1)) (only : only_sync X D₀ H n)
    (bound : k ≤ n) (hit : n ≤ k+2) (short : D₀ (n+1) < D₀ (k+1)+H)
    (step : liftedLevel X α (k+1) ≠ liftedLevel X α k) :
    ∃ i, k ≤ i+2 ∧ D₀ (k+1) < D₀ (i+1)+H ∧
      Swing (liftedLevel X α) (liftedLevel Y β) (direction X) (direction Y) i k := by
  have time : D₀ 0+H ≤ D₀ (k+1) := by
    rw [two_mul,←add_assoc] at late
    exact le_of_add_le_add_right (late.trans short.le)
  have changed : (X (k+1)).age ≠ (X k).age := by
    intro eq
    apply step
    unfold liftedLevel levels Seventeen.height centerDist
    rw [a.fixed k (Nat.lt_succ_of_le bound),unroll,eq,(offset_zero _ _).mpr rfl,add_zero]
  obtain ⟨i,l,b,v,held,act⟩ := a.call k (Nat.lt_succ_of_le bound) time changed
  have addr := a.fixed k (Nat.lt_succ_of_le bound)
  have call := act.order (a.neighbors i (by omega)) (a.neighbors _ (by omega : k+1 ≤ n+1)).this.1
    (by rw [addr,held k l le_rfl]) l held (u:=α)
  exact ⟨i,b,v,rephase_order p q (scale i (l.trans bound) (by omega))
    l held addr (only k bound short changed) call⟩

/-- A last linked observation stays linked after one real jump
unless one of the two actual age changes in the preceding
upper dwell was unmarked. No initial link is assumed. -/
theorem late_links (a : Warm X Y r D₀ H (n+1)) (b : Warm Y X (!r) D₀ H (n+1))
    (ordered : ∀ i j, i ≤ j → j ≤ n+1 → D₀ i ≤ D₀ j)
    (pos : 0 < H) (late : D₀ 0+2*H ≤ D₀ (n+1))
    (only : only_sync X D₀ H n) (also : only_sync Y D₀ H n)
    (linked₀ : siblings (X n).toCell (Y n).toCell r) :
    siblings (X (n+1)).toCell (Y (n+1)).toCell r := by
  obtain ⟨α,β,p,q,link,scale⟩ := lift_now a b (Nat.le_succ n) linked₀
  have rev (i : ℕ) (l : i ≤ n) (k : n ≤ i+4) :
      |unroll X α i - unroll Y β i| ≤ 9 := by rw [abs_sub_comm]; exact scale i l k
  let ready (k : ℕ) := n ≤ k+2 ∧ D₀ (n+1) < D₀ (k+1)+H
  have now : ready n := ⟨by omega,lt_add_of_pos_right _ pos⟩
  have h : ∃ i, ready i := ⟨_,now⟩
  let m := Nat.find h
  have during {i : ℕ} (l : m ≤ i) (k : i ≤ n) : ready i := by
    obtain ⟨t,d⟩ : ready m := Nat.find_spec h
    exact ⟨by omega,d.trans_le (add_le_add_left (ordered _ _ (Nat.succ_le_succ l)
      (Nat.succ_le_succ k)) _)⟩
  apply Seventeen.adjacent (a.neighbors _ le_rfl) (residue p _) (residue q _)
  refine joined_swing (X:=direction X) (Y:=direction Y) (k:=m) link
    (fun i l => different_lifts (a.neighbors i (l.trans (Nat.le_succ _)))) ?_ ?_ ?_ ?_
  · intro i l k t
    obtain ⟨j,_,_,e⟩ := invite a p q scale late only k (during l k).1 (during l k).2 t
    exact ⟨j,e⟩
  · intro i l k t
    obtain ⟨j,_,_,e⟩ := invite b q p rev late also k (during l k).1 (during l k).2 t
    exact ⟨j,e⟩
  · intro t
    obtain ⟨j,u,v,e⟩ := invite a p q scale late only le_rfl now.1 now.2 t
    exact ⟨j,Nat.find_min' h (show ready j from ⟨u,v⟩),e⟩
  intro t
  obtain ⟨j,u,v,e⟩ := invite b q p rev late also le_rfl now.1 now.2 t
  exact ⟨j,Nat.find_min' h (show ready j from ⟨u,v⟩),e⟩

end
end Gacs.Paper.Seventeen.Locus
