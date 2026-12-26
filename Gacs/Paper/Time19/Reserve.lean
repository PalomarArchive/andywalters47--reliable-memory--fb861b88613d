module

public import Gacs.Paper.Time19.Race

/-! Only requests already made before a visible successor and
inside this actual attempt are paid. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Lift21
open scoped Classical Control
noncomputable section

structure Pair (f : Layout) (n : ℕ) (x : ℤ) where
  z : Visit
  k : ℕ
  d : Duel f n x
  l : ℕ
  b : Bool

namespace Pair
variable {f : Layout} {n : ℕ} {x : ℤ} (r : Pair f n x) (i : Fin 4)

def role := (slot r.d.three r.b i).1
def number := (slot r.d.three r.b i).2
def site := r.d.place (r.role i)
def bill (a : ℕ) : Request := ((r.role i).getD true,r.site i,a)

theorem innerSite : inner f n x (r.site i) := r.d.safe (enabled _ _ _)

end Pair

variable (p : Design) (n : ℕ) (x : ℤ) (w : Sample p.base) (i : ℕ)

def matched (r : Pair p.plan n x) := Race p n x w i r.z r.k r.d r.l r.b

structure Reserve (r : Pair p.plan n x) (j : Fin 4) (a : ℕ) : Prop where
  race : matched p n x w i r
  chosen : CallsAt (coin p n w (r.site j)) r.l (3*H p.plan n) (r.number j) a
  positive : 1 ≤ a
  stop : (start p.plan n:Time) ≤ a
  finish : (a:Time) ≤ byFinish p.plan n
  deadline : (a:Time) ≤ due p n w r.z
  before : current p n x w i a

variable {p n x w i} {r s : Pair p.plan n x} {j k : Fin 4} {a b : ℕ}

theorem matched.unique (h : matched p n x w i r) (g : matched p n x w i s) : r = s := by
  cases r
  cases s
  obtain ⟨e,f,q,t,d⟩ := Race.unique h g
  cases e
  cases f
  cases q
  cases t
  cases d
  rfl

namespace Reserve

theorem tag (h : Reserve p n x w i r j a) : Tag p n x w i r.z :=
  (show Race p n x w i r.z r.k r.d r.l r.b from h.race).head.tag

theorem past (h : Reserve p n x w i r j a) : r.z.date + 9*H p.plan n ≤ a := by
  have e : Race p n x w i r.z r.k r.d r.l r.b := h.race
  exact (max_le_iff.mp e.lead.now.1).1.trans h.chosen.eligible.1

theorem transfer {v : Sample p.base} (h : Reserve p n x w i r j a)
    (eq : agrees (sites p.plan n x) a w v) : Reserve p n x v i r j a := by
  have see := agreeSeen eq
  have late : r.z.date + 6*H p.plan n ≤ a :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans h.past
  refine ⟨Race.transfer h.race eq h.chosen.eligible.1,h.chosen.transfer ?_,
    h.positive,h.stop,h.finish,?_,h.before.transfer see⟩
  · exact fun _ e => coins_eq (r.innerSite j) eq (Nat.cast_le.mpr e)
  rw [← see.dueAt h.tag.near.inside late]
  exact h.deadline

theorem unique (h : Reserve p n x w i r j a) (g : Reserve p n x w i s j b) :
    r = s ∧ a = b := by
  obtain rfl := matched.unique h.race g.race
  exact ⟨rfl,h.chosen.unique g.chosen⟩

end Reserve
end
end Gacs.Paper.Frontier.Time19.Chase
