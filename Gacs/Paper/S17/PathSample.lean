module

public import Gacs.Paper.S17.ReadingLine
public import Gacs.Paper.S17.Sight

/-! G → 16.1. Trace a disputed pitch to a true ancestor, keeping exceptions only when the held site is displaced and a lateral cut is possible. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Fifteen Seventeen.Locus

/-- The exceptional column really reaches the final observation
by k charged grants. It is displaced from the inspection site.
At the sampled date it has not yet become a member, or lies
close enough to the period cut to invalidate the same-work walk. -/
structure Precursory {S D : Type} (A : Scene s S D) (a : Time) (o y : ℤ)
    (t b : Time) (m : ℕ) (w : Event) (k : ℕ) : Prop where
  reached : Path A a o w ⟨y,b⟩ k
  alive : heldFrom A o t w
  displaced : w.x ≠ y
  near : 25*k ≤ s.Q
  base : Twelve.colony w.x (atCell A ⟨w.x,t⟩).toHead = o
  phase : (atCell A ⟨w.x,t⟩).kind ≠ .member ∨ ¬away (atCell A ⟨w.x,t⟩) (m+k)

/-- At a paid sample a missing pitch implies either a real
exposure in reach or an actual previous-period event. -/
def anchored {S D : Type} (A : Scene s S D) (a : Time) (o y : ℤ)
    (t b : Time) (m : ℕ) :=
  ∃ (w : Event) (k d : ℕ), heldFrom A o t w ∧ Path A a o w ⟨y,b⟩ k ∧
    25*k ≤ s.Q ∧ d ≤ k ∧ away (atCell A ⟨w.x,t⟩) (m+k) ∧
    Gap15.belonging A o w.x t ∧ Exposure A o y t m w.x d

def decision {S D : Type} (A : Scene s S D) (a : Time) (o y : ℤ)
    (t b : Time) (m : ℕ) := anchored A a o y t b m ∨ ∃ w k, Precursory A a o y t b m w k

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)
variable {o : ℤ} {m i k n : ℕ}

/-- If the sampled receipt sits at the target itself, the
residue is already forced, even prior to a member conversion. -/
theorem already
    (live : (atCell j.A ⟨Nineteen.place j.s o i,t⟩).kind.live)
    (position : Twelve.colony (Nineteen.place j.s o i)
      (atCell j.A ⟨Nineteen.place j.s o i,t⟩).toHead = o) :
    atIndex j.r j.h o i t := by
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  refine ⟨(j.ground.letters _ live).1,?_⟩
  change index (atCell j.A ⟨Nineteen.place j.s o i,t⟩).toHead = i
  apply mul_right_cancel₀ pos.ne'
  change o + (i:ℤ)*j.s.B - index (atCell j.A ⟨Nineteen.place j.s o i,t⟩).toHead * j.s.B = o at position
  omega

/-- From the actual date, either the correct coordinate is
present or the failing link of the physical walk is identified. -/
theorem inspect_route (f : Gap15.funded j.s)
    (inside : i < j.s.Q)
    (g : Search j.s j.L j.h (Nineteen.place j.s o i) a b)
    (e : Internal j.s a t b) (paid : 25*n ≤ j.s.Q)
    (l : linksTo j.A a o t ⟨Nineteen.place j.s o i,b⟩ n) :
    atIndex j.r j.h o i t ∨ decision j.A a o (Nineteen.place j.s o i) t b m := by
  obtain ⟨w,h,k,small,path⟩ := l
  have cost : 25*k ≤ j.s.Q := by omega
  have near := inspect cost path.reach
  have col := strip_scan (r:=j.r) (c:=j.c) (M:=j.M)
    rfl rfl rfl rfl j.ground g.dry g.old g.span w.x near
  have wt := j.see g near (le_self_add.trans (e.first.le.trans h.1)) path.ordered
  have base := h.colony col (j.protocol f).table e.first path.ordered wt
  have obs := h.2.2 t ⟨le_rfl,h.1⟩
  by_cases eq : w.x = Nineteen.place j.s o i
  · rw [eq] at obs base
    exact Or.inl (j.already obs base)
  by_cases prev : (atCell j.A ⟨w.x,t⟩).kind = .member ∧
      away (atCell j.A ⟨w.x,t⟩) (m+k)
  · have seen := j.see g near (le_self_add.trans e.first.le) (h.1.trans path.ordered)
    have now := h.current col (j.protocol f).table e.first path.ordered wt seen prev.1
    have reach := prev.2
    obtain ⟨d,dk,orient,row⟩ := run_to now.1 now.2 inside path.reach
      (by unfold away at reach ⊢; omega)
    rcases j.inspect_run (m:=m) f g e (by omega : 25*d ≤ j.s.Q) row
      (by unfold away at reach ⊢; omega) with yes|found
    · exact Or.inl (present_member (c:=j.c) (M:=j.M) rfl yes j.ground inside)
    exact Or.inr (.inl ⟨w,k,d,h,path,cost,dk,reach,now.1,found⟩)
  exact Or.inr (.inr ⟨w,k,path,h,eq,cost,base,not_and_or.mp prev⟩)

end Stage

end
end Gacs.Paper.Frontier
