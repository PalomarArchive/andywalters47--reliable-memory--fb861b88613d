module

public import Gacs.Paper.Time19.Visits

/-! Raw prefix used by one two-body target. A full marked letter
can cost six lower upper dwell times. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Lift21
open scoped Classical Control
noncomputable section

variable (f : Layout) (n : ℕ) (x u : ℤ)

def sites := Finset.Icc (x-156*big f n) (x+156*big f n)
def inner := x-120*big f n ≤ u ∧ u ≤ x+120*big f n
abbrev H : Time := upper f.R n

variable {f n x u} {p : Design} {w v : Sample p.base} {t : Time} {z : Visit}

theorem near.inside (k : near f n x u) : inner f n x u := by
  have m : 0 < big f n := by exact_mod_cast (scales_pos f.large (n+1)).1
  unfold near at k
  unfold inner
  omega

/-- Two bodies around a visited site are still inside the region. -/
theorem near.around (k : near f n x u) {y : ℤ} (d : |y-u| ≤ 2*(B f.R n:ℤ)) : inner f n x y := by
  have m : 0 < big f n := by exact_mod_cast (scales_pos f.large (n+1)).1
  have bnd : 23*(B f.R n:ℤ) ≤ big f n := by exact_mod_cast (Eleven.step f.large n).bigW
  rw [abs_le] at d
  unfold near at k
  unfold inner
  omega

theorem inner.thin (k : inner f n x u)
    (e : agrees (sites f n x) t w v) : agrees (band f n u) t w v := by
  intro i d y l
  refine e _ d _ ?_
  have bnd : 23*B f.R n ≤ B f.R (n+1) := (Eleven.step f.large n).bigW
  rw [band,Finset.mem_Icc] at l
  unfold inner big at k
  rw [sites,Finset.mem_Icc,big]
  omega

theorem inner.wide (k : inner f n x u)
    (y : ℤ) (a : y ∈ Ten.I (B f.R n) u true) :
    Lift21.left f n x ≤ y ∧ y < Lift21.right f n x := by
  have m := Ten.in_I.mp a
  have bnd : 23*B f.R n ≤ B f.R (n+1) := (Eleven.step f.large n).bigW
  unfold inner big at k
  norm_num [Lift21.left,Lift21.right,Lift21.guard,C₂,Twelve.span₀] at m ⊢
  omega

theorem inner.fits (k : inner f n x u) (b : Bool) (r : Time) :
    exposure f n (b,u,r) ⊆ zone f n x := by
  intro a d
  apply k.wide
  have m := Ten.in_I.mp (show a.1 ∈ Ten.I (B f.R n) u false from d.1)
  apply Ten.in_I.mpr
  simp only [Bool.false_eq_true,ite_false,ite_true] at m ⊢
  omega

def SeenThrough (p : Design) (n : ℕ) (x : ℤ) (w v : Sample p.base) (t : Time) :=
  ∀ z : Visit, inner p.plan n x z.site → z.date + 6*H p.plan n ≤ t →
    hist p.orbit n w z.site z.date = hist p.orbit n v z.site z.date

theorem agreeSeen (e : agrees (sites p.plan n x) t w v) : SeenThrough p n x w v t :=
  fun z a d => exactRead p.qread n z.site _ _ _ _ d (a.thin e)

theorem SeenThrough.flip (h : SeenThrough p n x w v t) : SeenThrough p n x v w t :=
  fun z a d => (h z a d).symm

theorem SeenThrough.liveAt (h : SeenThrough p n x w v t)
    (k : inner p.plan n x z.site) (d : z.date + 6*H p.plan n ≤ t) :
    live p.orbit n (p.germ n) w z ↔ live p.orbit n (p.germ n) v z := by
  unfold Lift21.live lengthAt Lift21.letter
  rw [h z k d]

theorem SeenThrough.sizeAt (h : SeenThrough p n x w v t)
    (k : inner p.plan n x z.site) (d : z.date + 6*H p.plan n ≤ t) :
    size p n w z = size p n v z := by
  unfold size lengthAt Lift21.letter
  rw [h z k d]

end
end Gacs.Paper.Frontier.Time19.Chase
