module

public import Gacs.Paper.Uniform.Strip
public import Gacs.Paper.S20.Control

/-! J → I, Corollary 8.11 on §19.5's real strip. A finite succession
of service windows drives the guarded work tape. A window only has
to serve sites that remain continuously free. No speed is inferred
from commutativity alone. -/

@[expose] public section

namespace Gacs.Paper.Uniform
open Nine Eight
open Strong (Word)
open scoped Classical
noncomputable section

variable {M : Computer} {p : Bits} {s k n u v : ℕ} {x y : ℤ}
    {η : Rows ℤ (Full M.work)}

/-- A free site cannot spend an entire service window without
an update. There is no obligation at a disabled site. -/
def serves (M : Computer) (s : ℕ) (η : Rows ℤ (Full M.work)) (u v : ℕ) :=
  ∀ x, inner s x → (∀ k, u ≤ k → k < v → x ∈ free (marching M) (η k)) →
    ∃ k, u ≤ k ∧ k < v ∧ η (k+1) x = nextRow (marching M) (η k) x

def windows (M : Computer) (s : ℕ) (η : Rows ℤ (Full M.work)) (n v : ℕ) :=
  ∃ t : ℕ → ℕ, t n ≤ v ∧ ∀ j, j < n →
    t j ≤ t (j+1) ∧ serves M s η (t j) (t (j+1))

/-- The particular observations started by a strip may have
arbitrary waiting times between service windows. -/
theorem nondecreasing (η : Rows ℤ (Full M.work)) (i : u ≤ v) (x : ℤ) :
    ages η u x ≤ ages η v x := by
  induction v, i using Nat.le_induction with
  | base => exact le_rfl
  | succ v _ ih => exact ih.trans (age_step η v x)

namespace Run
variable (z : Run M p s η)
include z

/-- Each slowest interior site can advance, including a site
next to a fixed wall. -/
theorem enabled_min (i : inner s x) (m : ∀ y, inner s y → ages η k x ≤ ages η k y) :
    x ∈ free (marching M) (η k) := by
  have a := z.accurate k
  have h (y) (l : linked x y) : waitsFor (η k x) (η k y) := by
    by_cases j : inner s y
    · exact (a.ready i j l).mpr (m y j)
    rw [z.walls (adjacent i l) j]
    exact fun q => False.elim (q.1 rfl)
  exact (may_iff M _ _).mpr ⟨(a.data x i).1,h _ (.inl rfl),h _ (.inr rfl)⟩

/-- Service of continuously free sites buys at least one further
synchronous date at every working position. -/
theorem advance (h : serves M s η u v)
    (a : ∀ y, inner s y → n ≤ ages η u y) (i : inner s x) :
    n+1 ≤ ages η v x := by
  by_contra! short
  have enabled (k) (l : u ≤ k) (r : k < v) : x ∈ free (marching M) (η k) := by
    apply z.enabled_min i
    intro y j
    exact ((nondecreasing η r.le x).trans (Nat.le_of_lt_succ short)).trans
      ((a y j).trans (nondecreasing η l y))
  obtain ⟨t,l,r,q⟩ := h x i enabled
  have c : η (t+1) x ≠ η t x := ne_of_eq_of_ne q (enabled t l r)
  have m : n ≤ ages η t x := (a x i).trans (nondecreasing η l x)
  have f := (nondecreasing η (Nat.succ_le_of_lt r) x).trans_lt short
  rw [ages,effective_step,ite_eq_right c] at f
  exact (Nat.not_lt_of_ge (Nat.succ_le_succ m)) f

/-- A finite sequence of n service windows moves every interior
clock through date n even when they start at different speeds. -/
theorem progress (w : windows M s η n v) (i : inner s x) : n ≤ ages η v x := by
  obtain ⟨t,e,h⟩ := w
  have all (j) (l : j ≤ n) : ∀ y, inner s y → j ≤ ages η (t j) y := by
    induction j with
    | zero => exact fun _ _ => Nat.zero_le _
    | succ j ih =>
      obtain ⟨_,b⟩ := h j l
      exact fun _ r => z.advance b (ih (Nat.le_of_succ_le l)) r
  exact (all n le_rfl x i).trans (nondecreasing η e x)

/-- Once the standard program has committed its designated
output, the actual asynchronous strip returns that value. -/
theorem reads {q a : ℕ} {b : Word q}
    (out : appears M (Nine.letters p) s n a b) (w : windows M s η n v) (i : Fin q) :
    η v ((a:ℤ)+i.val) 1 = binaryLetter (b i) := by
  have inside : inner s ((a:ℤ)+i.val) := by
    have l := out.2.1
    have r := out.2.2.1
    unfold inner
    omega
  have c := congrArg Cur ((z.accurate v).data _ inside).2
  have b₀ := congrFun c 1
  change current _ 1 = _ at b₀
  rw [(io_coordinates ..).2] at b₀
  exact b₀.trans ((appears_later out (z.progress w inside)).2.2.2 i)

end Run

/-- Instantiate the §20.2 consumer on its exact machine, argument
and time. The result supplied to the vote is observed at v. The
old strip outside the walls may contain any earlier computation. -/
theorem read_strip {s : Twelve.Level} {A : SelfOrg.Layer} (p : Twenty.Source)
    (f : Twenty.Frame s A) (k : Ten.Input A.S) (g : Twenty.compiled p f)
    (η : Rows ℤ (Full p.machine.work)) (v : ℕ)
    (z : Run p.machine (p.interpr ++ formInput p.rules f.params (Twenty.argument f k)) f.space η)
    (w : windows p.machine f.space η f.time v)
    (old : Config ℤ (Full p.machine.work)) (i : Fin f.n) :
    evolve (computer p.machine).Tr
      (reset _ f.space (inputText p.interpr p.rules f.params (Twenty.argument f k)) old)
      f.time (f.pos+i.val:ℤ) 1 = η v (f.pos+i.val:ℤ) 1 := by
  have c := (computes_commutative ..).mpr g.1
  exact (interpret_strip c _ _ g.2 old i).trans
    (z.reads (appears_later (g.1.2 _) g.2) w i).symm

end
end Gacs.Paper.Uniform
