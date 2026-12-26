module

public import Gacs.Paper.S15.GermOrder

/-! Additional parental incidence expressly
counted by the explanation on p.150. The
earlier letter, later update, actual site,
caller, permission, parent choice and dates
are all checked. See #4149. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {x : ℤ} {n : ℕ} {p q : Event}

def germRead (i k : Event) (j : Bool) :=
  let u := view A.M.L A.F A.M.B (atTime A.h i.t) k.x
  i.x = Ten.shift k.x j A.M.B ∧
  leftValue A.h k.x k.t (A.h k.x i.t) ∧
  Ten.produced A.M.L A.M.Tr
    (Ten.neighborhood A.M.L A.M.B (atTime A.h i.t) k.x) (A.h k.x k.t) ∧
  Fourteen.parent u (atCell A k) (germCall u) j

def germStep (i k : Event) :=
  i.t+A.M.P.lower/2 ≤ k.t ∧ k.t < i.t+3*A.M.P.upper ∧
  ∃ j, germRead A i k j

def slowStep (i k : Event) := steep A i k ∨ germStep A i k
def link150 (i k : Event) := link A i k ∨ germStep A i k

/-- The new case is a genuine germ-to-germ
edge, with displacement B, equal ages and
colors, and an unannounced donor. Its dates
respect the same bounds as parental links. -/
theorem germ_data (d : germStep A p q) :
    p.t < q.t ∧ |p.x-q.x| = A.M.B ∧
    (atCell A p).kind = .germ ∧ (atCell A q).kind = .germ ∧
    (atCell A p).age = (atCell A q).age ∧ (atCell A p).color = (atCell A q).color ∧
    (A.F (A.h p.x p.t)).dying.self = false := by
  obtain ⟨a,_,j,b,_,_,c⟩ := d
  obtain ⟨_,_,e,f,k,_⟩ := parent_site A.M.L A.F c
  have m := (location A.M.L A.F (explained _ _ _ _ c.1).2.2.2.2.2.1).2.2
  have g := c.1.2.2.2.1.2.2.1.mp c.1.1.1
  rw [m] at g
  refine ⟨(lt_add_of_pos_right _ (half_pos A.M.P.pos)).trans_le a,?_,?_,c.1.1.1,?_,?_,?_⟩
  · rw [b]; cases j <;> simp [Ten.shift]
  all_goals
    simp only [atCell,b]
    first | exact g | exact e.symm | exact f.symm | exact k

/-- A non-source activation with the
written germ assignment and correctly issued
wishes supplies a real predecessor at the
previous integer date, costing one step. -/
theorem grid_germ (g : Grid A) (r : germWrites A)
    (t : intact A x (n+1)) (h : soundRow A x n)
    (w : ∀ y, |y-x| ≤ 1 → authored A y n)
    (b : grown A (tick x (n+1))) :
    ∃ y, |y-x| ≤ 1 ∧ intact A y n ∧ liveAt A y n ∧
      germStep A (tick y n) (tick x (n+1)) := by
  have c := g.correct _ _ t h
  have z := germ_production A g r c b
  obtain ⟨j,e⟩ := germ_parent (expansion_explains z)
    (fun _ a => directed_explanation A g w a)
  let y := Ten.shift x j A.M.B
  have i : germStep A (tick y n) (tick x (n+1)) := by
    refine ⟨?_,?_,j,rfl,old_row A g,c,e⟩
    · rw [g.period]
      simp only [tick,Nat.cast_succ,Ten.one]
      exact add_le_add_right (by norm_num) _
    · rw [g.period]
      simp only [tick,Nat.cast_succ,Ten.one]
      exact add_lt_add_right (by norm_num) _
  have k := germ_data A i
  have l : |y-x| = 1 := k.2.1.trans (by simp [g.width])
  have f : (A.F (A.h y n)).kind = .germ := k.2.2.1
  exact ⟨y,l.le,h _ l.le,by simp [liveAt,f,Kind.live],i⟩

end
end Gacs.Paper.Fifteen
