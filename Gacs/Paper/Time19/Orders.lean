module

public import Gacs.Paper.Time19.Apart

/-! The physical bottom starts uniformly. Its first contested
pair needs the 100 event on the fourth switch, with requests at 2.
Later reservations are made by the observed race. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Lift21
open scoped Classical Control
noncomputable section

def opening (x : ℤ) (j : Fin 4) : Request :=
  (decide (j.val ≠ 0),x+j.val,2)

def cap (f : Layout) (n : ℕ) := 2 + byFinish f n + 3*H f n

variable (p : Design) (n : ℕ) (x : ℤ) (w : Sample p.base)

def Order (i : ℕ) (j : Fin 4) (r : Request) :=
  if n = 0 ∧ i = 0 then j.val < 3 ∧ r = opening x j
  else ∃ u a, Reserve p n x w i u j a ∧ r = u.bill j a

def ask (i : ℕ) (j : Fin 4) :=
  if h : ∃ r, Order p n x w i j r then some h.choose else none

variable {p n x w} {i l : ℕ} {j k : Fin 4} {r s : Request}

theorem Order.unique (a : Order p n x w i j r) (b : Order p n x w i j s) : r = s := by
  unfold Order at a b
  split at a <;> rename_i h
  · rw [ite_eq_left h] at b
    exact a.2.trans b.2.symm
  rw [ite_eq_right h] at b
  obtain ⟨_,_,u,rfl⟩ := a
  obtain ⟨_,_,v,rfl⟩ := b
  obtain ⟨rfl,rfl⟩ := u.unique v
  rfl

theorem ask_iff : ask p n x w i j = some r ↔ Order p n x w i j r := by
  unfold ask
  split
  · rename_i e
    exact ⟨fun h => Option.some.inj h ▸ e.choose_spec,fun g =>
      congrArg some (e.choose_spec.unique g)⟩
  rename_i e
  exact ⟨by simp,fun g => False.elim (e ⟨_,g⟩)⟩

theorem Order.transfer {v : Sample p.base} (a : Order p n x w i j r)
    (eq : agrees (sites p.plan n x) (anchorTime r) w v) : Order p n x v i j r := by
  unfold Order at a ⊢
  split <;> rename_i e
  · rwa [ite_eq_left e] at a
  rw [ite_eq_right e] at a
  obtain ⟨_,t,h,rfl⟩ := a
  exact ⟨_,_,h.transfer eq,rfl⟩

theorem Order.window (a : Order p n x w i j r) :
    1 ≤ anchorTime r ∧ anchorTime r + 3*H p.plan n ≤ cap p.plan n := by
  unfold Order at a
  split at a
  · rw [a.2]
    exact ⟨by norm_num [opening,anchorTime],add_le_add_left le_self_add _⟩
  obtain ⟨_,t,h,rfl⟩ := a
  exact ⟨by change 1 ≤ (t:Time);exact_mod_cast h.positive,add_le_add_left (h.finish.trans le_add_self) _⟩

theorem openingInside (f : Layout) (y : ℤ) (j : Fin 4) :
    inner f 0 y (y+j.val) := by
  have m : 0 < big f 0 := by exact_mod_cast (scales_pos f.large (0+1)).1
  unfold inner
  omega

theorem Order.inside (a : Order p n x w i j r) :
    exposure p.plan n r ⊆ zone p.plan n x := by
  unfold Order at a
  split at a
  · rename_i h
    rw [a.2,h.1]
    exact (openingInside _ _ _).fits _ _
  obtain ⟨u,_,_,rfl⟩ := a
  exact (u.innerSite j).fits _ _

end
end Gacs.Paper.Frontier.Time19.Chase
