module

public import Gacs.Paper.Gap15.Moving

/-! G → 15.16. Exclude member entry from the moving boundary using the paid healing and simultaneous sibling proof. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n i k : ℕ} {o origin : ℤ} {q r : Event}

namespace Boundary
variable {b : Boundary p n}

/-- A right-edge member activation in the cleared strip would
have made a strong left sibling, or used a donor killed inside
the read lag. Both alternatives are impossible with the actual
weak edge and the 14.18 service tests. -/
theorem Border.rightGerm (d : Protocol p) (v : b.surveyed o)
    (path : b.Moving) (hi : i ≤ n) (c : b.Border o origin k i r q)
    (end' : q.t ≤ b.endTime) (a : r.x = b.site i) :
    (atCell A q).kind = .germ ∧ (atCell A r).kind = .germ := by
  obtain ⟨t,j,lag,z,sw,e,h,m,w⟩ := c.act
  have b₀ := v i hi
  obtain ⟨rfl,mesh'⟩ := c.atRight hi a b₀.width m
  have next := (lt_add_of_pos_right _ (quarter_pos s)).trans_le lag
  have read : (atCell A r).kind = (atCell A ⟨q.x,t⟩).kind := by
    have y := (w.copy d.table b₀.width).2.2.1
    change (A.F (A.h r.x r.t)).kind = _
    rw [m]
    exact y
  rcases w.2.1 with ⟨g,_⟩|⟨member,_⟩
  · exact ⟨(congrArg (fun z : Cell s => z.kind) (same_letter e).1).trans g,read.trans g⟩
  have clear : (b.beforeEnd hi).Departures :=
    fun z y => path.departures z (y.trans_le hi)
  have q₀ := vacated b₀ clear mesh' c.span.1 c.span.2.le d.wait
  have obs : Checked A r.x r.t t := by
    rw [a]
    exact ⟨path.tests i hi r.t c.span,fun y l u =>
      path.guard i hi y ⟨c.span.1.trans_lt l,u.trans (z.trans end')⟩⟩
  have k₀ : Checked A (near A q.x true) r.t t := by rwa [← m]
  obtain ⟨alive,sib⟩ := d.together w member q₀ k₀ next.le h
  have x₀ := c.beforeExit a z (by rw [m]; exact alive)
  apply False.elim
  apply path.weak i hi t (c.span.1.trans_lt next) x₀
  rw [←a,m]
  exact ⟨q.x,r.t,next,sw,w.parentAt member next,sib⟩

/-- The only sources still capable of entering the sweep are
an old activation from the fixed left cut or a germ from the
right. Both cases retain the full chain of productive writes. -/
theorem noRightMember (d : Protocol p) (v : b.surveyed o) (path : b.Moving)
    {x : Event} (last : x.t ≤ b.endTime) (bad : b.exception o origin k x) :
    ∃ i ≤ n, ∃ r q, b.Border o origin k i r q ∧
      (r.x = (b.strip o).l ∨
        (r.x = b.site i ∧ (atCell A q).kind = .germ ∧ (atCell A r).kind = .germ)) ∧
      Relation.ReflTransGen (older A origin (b.time 0) k) q x := by
  obtain ⟨i,h,r,q,c,y⟩ := bad
  refine ⟨i,h,r,q,c,?_,y⟩
  exact c.side.imp_right (fun a => ⟨a,c.rightGerm d v path h ((older_dates y).trans last) a⟩)

end Boundary

end
end Gacs.Paper.Gap15
