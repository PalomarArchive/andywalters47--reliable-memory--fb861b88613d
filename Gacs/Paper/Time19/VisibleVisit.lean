module

public import Gacs.Paper.Time19.Region

/-! A visit is fixed once its own letter and earlier letters can be
read from the raw prefix. No future extension can change a past tie. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Lift21
open scoped Classical Control
noncomputable section

variable {p : Design} {n : ℕ} {x : ℤ} {w v : Sample p.base} {z y : Visit} {i j : ℕ}

variable {t : Time}

theorem SeenThrough.dueAt (h : SeenThrough p n x w v t)
    (k : inner p.plan n x z.site) (d : z.date + 6*H p.plan n ≤ t) :
    due p n w z = due p n v z := by
  unfold due Lift21.attempt lengthAt Lift21.letter
  rw [h z k d]

theorem SeenThrough.incomingAt (h : SeenThrough p n x w v t)
    (l : ℕ) (d : (l:Time) + 6*H p.plan n ≤ t) (u : ℤ) :
    incoming p n x w l u ↔ incoming p n x v l u := by
  apply and_congr_right
  intro q
  exact h.liveAt (z := ⟨u,l⟩) (near.inside ⟨q.1,q.2.1⟩) d

theorem SeenThrough.laterAt (h : SeenThrough p n x w v t)
    (k : inner p.plan n x z.site) (d : z.date + 6*H p.plan n ≤ t)
    (l : ℕ) (r : (l:Time) + 6*H p.plan n ≤ t) (u : ℤ) :
    opportunity p n x w z l u ↔ opportunity p n x v z l u := by
  unfold opportunity
  apply and_congr_right
  intro q
  rw [h.dueAt k d,h.liveAt (z := ⟨u,l⟩) q.inside r,
    h.sizeAt k d,h.sizeAt (z := ⟨u,l⟩) q.inside r]

theorem Tag.transfer (g : Tag p n x w i z) (h : SeenThrough p n x w v t)
    (d : z.date + 6*H p.plan n ≤ t) : Tag p n x v i z := by
  induction g with
  | first a =>
    apply Tag.first
    exact a.transfer fun _ l => h.incomingAt _ ((add_le_add_left (Nat.cast_le.mpr l) _).trans d)
  | step g a ih =>
    have prev := (add_le_add_left a.now.2.1.le (6*H p.plan n)).trans d
    exact .step (ih prev) (a.transfer fun _ l => h.laterAt g.near.inside prev _
      ((add_le_add_left (Nat.cast_le.mpr l) _).trans d))

/-- Continue taking requests only until a successor becomes observable.
A fresh round cannot ask until at least three dwells later. -/
def current (p : Design) (n : ℕ) (x : ℤ) (w : Sample p.base) (i : ℕ) (t : Time) :=
  ∀ y, Tag p n x w (i+1) y → t < y.date + 6*H p.plan n

theorem current.transfer (a : current p n x w i t) (h : SeenThrough p n x w v t) :
    current p n x v i t := by
  intro y d
  by_contra! late
  exact (a y (d.transfer h.flip late)).not_ge late

theorem current.le_later (a : current p n x w i t) (lt : i < j) (h : Tag p n x w j y) :
    t < y.date + 6*H p.plan n := by
  obtain ⟨z,g,e⟩ := h.prior (i:=i+1) lt
  exact (a z g).trans_le (add_le_add_left e _)

end
end Gacs.Paper.Frontier.Time19.Chase
