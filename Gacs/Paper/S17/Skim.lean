module

public import Gacs.Paper.S17.Across

/-! Lemma 17.2(1) → §20.2. Iterate horizontal Purge
reads on one physical history in a direction with enough
interior addresses. This handles a moving exposure. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Event Scene atCell)
variable {s : Level} {S D : Type} {A : Scene s S D} {I : Set ℤ} {x : ℤ}
    {a T t : Time} {f : Gap15.Fields A} {n : ℕ} {j : Bool}

def addressRoom (s : Level) (j : Bool) (i : ℤ) : ℤ :=
  if j then (s.Q:ℤ)-1-i else i

/-- Choose a direction with 21 nonterminal steps left,
including for a legal extension beside the true colony. -/
theorem far_side (z : Head s) (room : 100000 ≤ s.Q) :
    ∃ j, (delta:ℤ) ≤ addressRoom s j (index z) := by
  by_cases d : (delta:ℤ) ≤ index z
  · exact ⟨false,d⟩
  exact ⟨true,by simp only [addressRoom,ite_true,delta] at *; omega⟩

namespace Scan
variable (b : Scan f I a T) (w : Purging A)
include b w

/-- Each backward Purge window forces one further physical
body on the same side. No two sites need expose or switch
at the same instant. -/
theorem skim (k : ℕ) (g : Detached A I a ⟨x,t⟩)
    (e : a+46*A.M.P.upper+(k:Time)*(266*A.M.P.upper) ≤ t) (d : t ≤ T)
    (v : durable (atCell A ⟨x,t⟩) n) (m : n+1597*k ≤ 40000)
    (r : (k:ℤ) ≤ addressRoom s j (index (atCell A ⟨x,t⟩).toHead)) :
    ∃ u, Detached A I a ⟨x+(k:ℤ)*(sign j*A.M.B),u⟩ := by
  induction k generalizing x t n with
  | zero => simpa using (show ∃ u, Detached A I a ⟨x,u⟩ from ⟨t,g⟩)
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at e
    have ne : ¬endCell j (atCell A ⟨x,t⟩).toHead := by
      cases j <;> simp only [addressRoom,endCell,endAddr,Bool.false_eq_true,ite_true,ite_false]
        at r ⊢ <;> omega
    obtain ⟨u,q⟩ := exists_add_of_le (le_add_self.trans e :
      266*A.M.P.upper ≤ t)
    rw [add_comm] at q
    have eu := le_of_add_le_add_right (e.trans q.le)
    have h : a+46*A.M.P.upper ≤ u := le_self_add.trans eu
    have mk : n+1596 ≤ 40000 := Nat.le_trans (Nat.add_le_add_left (by
      rw [Nat.mul_succ]
      exact le_trans (by decide : 1596 ≤ 1597) (Nat.le_add_left _ _)) _) m
    obtain ⟨i,l,p,g₀,v₀,r₀,test⟩ := b.support_read (j:=j) (u:=u) w g v mk h q.symm d ne
    have e₀ : ¬endCell j (atCell A ⟨x,i⟩).toHead := by
      unfold endCell
      rw [r₀]
      exact ne
    obtain ⟨g₁,r₁,v₁⟩ := b.across g₀ (h.trans l) (p.trans d) v₀ e₀ test
    have r₂ : (k:ℤ) ≤ addressRoom s j
        (index (atCell A ⟨Gap15.near A x j,i⟩).toHead) := by
      rw [r₁,r₀]
      cases j <;> simp only [addressRoom,sign,Bool.false_eq_true,ite_true,ite_false] at r ⊢ <;>
        omega
    obtain ⟨z,c⟩ := ih g₁ (eu.trans l) (p.trans d) v₁ (by omega) r₂
    have eq : x+((↑(k+1:ℕ)):ℤ)*(sign j*A.M.B) =
        Gap15.near A x j+(k:ℤ)*(sign j*A.M.B) := by
      cases j <;> simp [Gap15.near,Ten.shift,sign] <;> ring
    rw [eq]
    exact ⟨z,c⟩

/-- A remaining Member or late extension or germ has a
live exterior ancestor since the clean interval began.
This proves the Purge exclusion of isolated old stock. -/
theorem source (e : a+5632*A.M.P.upper ≤ t) (d : t ≤ T)
    (v : durable (atCell A ⟨x,t⟩) 6463) (live : (atCell A ⟨x,t⟩).kind.live) :
    ∃ y : Event, y.x ∉ I ∧ a ≤ y.t ∧ (atCell A y).kind.live ∧ reachesPoint A y ⟨x,t⟩ := by
  by_contra! k
  have g : Detached A I a ⟨x,t⟩ := ⟨le_self_add.trans e, live, by
    intro z l r h
    by_contra m
    exact k z m l r h⟩
  obtain ⟨i,r⟩ := far_side (atCell A ⟨x,t⟩).toHead b.room
  obtain ⟨u,c⟩ := b.skim w delta g (by
    rw [show a+46*A.M.P.upper+(delta:Time)*(266*A.M.P.upper) =
      a+5632*A.M.P.upper by norm_num [delta]; ring]
    exact e) d v (by decide) r
  have y := b.short _ c.here _ g.here
  simp only [add_sub_cancel_left] at y
  cases i <;> simp [sign] at y

end Scan

end
end Gacs.Paper.Seventeen
