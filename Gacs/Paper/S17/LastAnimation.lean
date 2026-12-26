module

public import Gacs.Paper.S17.SteadyColumn
public import Gacs.Paper.Gap15.AreaOpening

/-! G → 16.3. Apply the actual ingress computation to the single damaged column after any nonlive switch. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

/-- Exactly one physical lattice coordinate, with no demand
on non-grid starts or neighboring colony boundaries. -/
def oneGap (s : Level) (x : ℤ) : OpenGap := ⟨x-1,x+s.B⟩

/-- Only the chosen site lies on the single-column mesh. -/
theorem one_mesh : mesh s (oneGap s x) y ↔ y = x := by
  have g : (0:ℤ) < s.B := by exact_mod_cast (limits s).2.1
  change ((x-1 < y ∧ y < x+s.B) ∧ (s.B:ℤ) ∣ x+s.B-y) ↔ _
  constructor
  · rintro ⟨⟨l,k⟩,d⟩
    have := Int.le_of_dvd (sub_pos.mpr k) d
    omega
  rintro rfl
  exact ⟨⟨by omega,by omega⟩,by simp⟩

/-- Witness for a single activation and the uninterrupted member
lifetime that carries its observation. -/
structure Taken (A : Scene s S D) (x : ℤ) (a b : Time) (o : ℤ) (u v : Time)
    (side : Bool) : Prop where
  first : a < u
  read : u+s.low/4 ≤ v
  latest : v ≤ b
  early : v < u+A.M.P.upper
  change : switch A.h x v
  grant : Ingress A x u v side
  kept : ∀ t ∈ Set.Icc v b, belonging A o x t

namespace Column
variable (c : Column A x a b)
include c

/-- A real dead switch on a single column supplies all the
sweep inputs needed by the §15.16 ingress computation. -/
theorem broken (f : Table A) (orders : germOrders A)
    (budget : byTime s a b m) (slack : stopAt s + m < s.U-1)
    (mem : belonging A o x b) (trouble : ¬unbroken A x a b) :
    ∃ u v side, Taken A x a b o u v side := by
  unfold unbroken at trouble
  push Not at trouble
  obtain ⟨d,⟨after,upto⟩,act,off⟩ := trouble
  let w : Sweep A (oneGap s x) a b := {
    ground := c.ground
    width := c.width
    low := c.low
    date := fun _ => d
    stamp := by
      intro y hy
      rw [one_mesh.mp hy]
      exact ⟨after.le,upto,act,off⟩
    clean := by
      intro y hy t ht sw
      rw [one_mesh.mp hy] at sw ⊢
      exact c.check t ⟨after.trans ht.1,ht.2⟩ sw }
  have halo₀ : halo A (oneGap s x) a b := by
    intro y hy
    rw [one_mesh.mp hy]
    exact c.other
  obtain ⟨u,v,j,l,r,e,n,g,h,h'⟩ := w.grant f (one_mesh.mpr rfl) upto le_rfl mem
    orders c.ready halo₀ budget slack
  exact ⟨u,v,j,after.trans l,r,e,n,g,h,h'⟩

end Column

end
end Gacs.Paper.Seventeen.Locus
