module

public import Gacs.Paper.Gap15.Rim

/-! G → 15.16. Retrace earlier sweeps at the date of the donor read, preserving the entire path. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {n k : ℕ}
    {p : Fields A} {o origin : ℤ} {a : Time} {x : Event}

def older (A : Scene s S D) (origin : ℤ) (a : Time) (k : ℕ) (p q : Event) :=
  anomalous A origin a k p ∧ anomalous A origin a k q ∧ fact A p q

namespace Boundary
variable (b : Boundary p n)

/-- The earlier read occurs at one of the two actual endpoints,
or a strictly shorter prefix already contains its own anomalous
donor. This distinction avoids treating sites that have not yet
had their *last* crossing as outside the physical interval. -/
theorem peel (table : Table A) (v : b.Survey o) (u : FromArrival v.sweep origin k x) :
    ∃ j ≤ n, ∃ r q, Relation.ReflTransGen (older A origin (b.time 0) k) q x ∧
      (b.Border o origin k j r q ∨ (j < n ∧ mesh s (b.bay o j) r.x ∧
        b.time j ≤ r.t ∧ r.t < b.time (j+1) ∧ tracked (atCell A r).kind ∧
        older A origin (b.time 0) k r q)) := by
  obtain ⟨r,q,⟨prev,inside,d,e,src,target,wr⟩,path⟩ := u
  have backup := wr
  obtain ⟨z,dir,f,g,h,m,_,l,c⟩ := backup
  have w := (lt_add_of_pos_right _ (quarter_pos s)).trans_le (f.trans (g.trans e))
  have st := (v.sweep.stamp q.x inside.1).1.trans d.le
  obtain ⟨j,bound,left,right⟩ := b.locate st w
  have f₀ : Relation.ReflTransGen (older A origin (b.time 0) k) q x :=
    Relation.ReflTransGen.mono (r := OlderLink v.sweep origin k)
      (fun _ _ u => u.2.2.2) _ _ path
  refine ⟨j,bound,r,q,f₀,?_⟩
  have u₀ := b.within v.positive inside.1
  have before := b.further u₀.1 u₀.2 bound d right
  have stop (p₀ : r.x = b.site j) (_span : b.time (j+1) ≤ q.t) :
      (j = n ∧ q.t ≤ b.time (n+1)) ∨ ¬(atCell A ⟨r.x,b.time (j+1)⟩).kind.live := by
    rcases bound.eq_or_lt with end'|step
    · exact Or.inl ⟨end',e⟩
    right
    rcases b.jump j step with back|away
    · have m₀ : b.site (j+1) = b.site j-s.B := by rw [site,site,back]; ring
      have y : b.site (j+1) = q.x := by
        unfold near at l
        rw [v.width] at l
        rw [←p₀] at m₀ before
        cases dir <;> simp only [Ten.shift,Bool.false_eq_true,ite_false,ite_true] at l <;> omega
      have z₀ := (b.finalVisit u₀.1 u₀.2).2.2 (j+1) step y.le
      have time := b.time_mono (Nat.le_succ_of_le (b.finalVisit u₀.1 u₀.2).1.le)
        z₀
      have bad : b.time (j+1) ≤ b.crossedAt q.x :=
        time.trans (b.ordered _ (b.finalVisit u₀.1 u₀.2).1.le)
      exact False.elim (right.not_ge (bad.trans d.le))
    rw [p₀]
    exact (v.deaths j step away).2.2
  rcases b.rim v.width inside.1 before ⟨dir,l⟩ with y|y|mesh'
  · exact Or.inl ⟨⟨left,right⟩,Or.inl y,⟨inside.1.1.1,before⟩,src,target,stop,wr⟩
  · exact Or.inl ⟨⟨left,right⟩,Or.inr y,⟨inside.1.1.1,before⟩,src,target,stop,wr⟩
  have old : tracked (atCell A r).kind := by
    have eq : (atCell A r).kind = (atCell A ⟨q.x,z⟩).kind := by
      change (A.F (A.h r.x r.t)).kind = _
      rw [l]
      exact (c.copy table v.width).2.2.1
    rw [eq]
    exact c.2.1.imp (fun v => v.1) (fun v => v.1)
  refine Or.inr ⟨lt_of_le_of_ne bound ?_,mesh',left,right,old,src,target,
    z,f,g,h,m,Or.inr ⟨dir,l,c⟩⟩
  intro eq
  subst j
  exact prev (b.behind (l := le_rfl) v mesh' left)

end Boundary

end
end Gacs.Paper.Gap15
