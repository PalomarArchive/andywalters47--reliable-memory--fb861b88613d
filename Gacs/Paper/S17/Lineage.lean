module

public import Gacs.Paper.S17.DepthTrace

/-! Definitions 15.1 and 17.1 → Lemma 17.2(1).
Successors of any exterior support are tracked by the
actual path relation. Depth alone is not treated as proof
that a current physical row is intact. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Event Scene Ground atCell path)
open Gap15 (viewed)
variable {s : Level} {S D : Type} {A : Scene s S D} {I : Set ℤ} {x : ℤ}
    {a u t T : Time} {p q r : Event} {j : Bool} {n : ℕ}

def reachesPoint (A : Scene s S D) (p q : Event) := ∃ ps, path A p ps q

/-- The empty path at an event. -/
theorem reachesPoint.here (A : Scene s S D) (p : Event) : reachesPoint A p p :=
  ⟨[],.nil _⟩

/-- Actual traces concatenate at an actual common endpoint. -/
theorem reachesPoint.then_step (b : reachesPoint A p q) (d : reachesPoint A q r) :
    reachesPoint A p r := by
  obtain ⟨v,h⟩ := b
  obtain ⟨w,c⟩ := d
  exact ⟨_,Fifteen.join h c⟩

/-- This event is live and has no exterior live ancestor
since the end of damage, including through other sites. -/
structure Detached (A : Scene s S D) (I : Set ℤ) (a : Time) (p : Event) : Prop where
  late : a ≤ p.t
  live : (atCell A p).kind.live
  localOnly : ∀ y, a ≤ y.t → (atCell A y).kind.live → reachesPoint A y p → y.x ∈ I

/-- A detached cell itself lies in the tested opening. -/
theorem Detached.here (b : Detached A I a p) : p.x ∈ I :=
  b.localOnly p b.late b.live (reachesPoint.here A p)

/-- Earlier live vertices of a confined trace remain confined. -/
theorem Detached.back (b : Detached A I a p) (l : a ≤ q.t)
    (g : (atCell A q).kind.live) (c : reachesPoint A q p) : Detached A I a q :=
  ⟨l,g,fun y d e h => b.localOnly y d e (h.then_step c)⟩

/-- The physical interior, clean after the fault and narrow
in units of the lower robust body size. -/
structure Interior (A : Scene s S D) (I : Set ℤ) (a T : Time) : Prop where
  ground : Ground A
  short : ∀ y ∈ I, ∀ z ∈ I, |y-z| < (delta:ℤ)*A.M.B
  survey : ∀ y ∈ I, ∀ u, a ≤ u → u ≤ T → Fifteen.tested A ⟨y,u⟩ ∧ guard A.M A.h y u true

namespace Interior
variable (b : Interior A I a T) (w : liveWatch A)
include b

/-- After one upper period the latest confirming read lies
inside the tested part of the column. -/
theorem surveyed (h : x ∈ I) (e : a+A.M.P.upper ≤ t) (d : t ≤ T) : viewed A x t :=
  fun _ y g => b.survey _ h _ (le_of_add_le_add_right (e.trans g.le)) (y.trans d)

include w

/-- Every unit of excess stored depth gives an earlier
live vertex displaced by an additional body in the same
direction, on an actual trace. -/
theorem backwards (n : ℕ) (g : Detached A I a ⟨x,t⟩) (k : n < depthAt A x t j)
    (e : a+(n:Time)*(2*A.M.P.upper) ≤ t) (d : t ≤ T) :
    ∃ u, Detached A I a ⟨x+(n:ℤ)*(sign j*A.M.B),u⟩ ∧
      reachesPoint A ⟨x+(n:ℤ)*(sign j*A.M.B),u⟩ ⟨x,t⟩ := by
  induction n generalizing x t with
  | zero => simpa using (show ∃ u, Detached A I a ⟨x,u⟩ ∧ reachesPoint A ⟨x,u⟩ ⟨x,t⟩ from
      ⟨t,g,reachesPoint.here _ _⟩)
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at e
    have l : a+A.M.P.upper ≤ t := by
      rw [two_mul,←add_assoc] at e
      exact (add_le_add_left (le_self_add.trans le_self_add) _).trans e
    obtain ⟨u,q,r,z,y,_,p₀⟩ :=
      depth_step b.ground w (b.surveyed g.here l d) g.live (le_add_self.trans l) k
    have ee := le_of_add_le_add_right (e.trans r.le)
    have s₀ : Detached A I a ⟨Gap15.near A x j,u⟩ :=
      g.back (le_self_add.trans ee) y.2.1 p₀
    obtain ⟨v,c,ps⟩ := ih s₀ z ee (q.le.trans d)
    have eq : x+((↑(n+1:ℕ)):ℤ)*(sign j*A.M.B) =
        Gap15.near A x j+(n:ℤ)*(sign j*A.M.B) := by
      cases j <;> simp [Gap15.near,Ten.shift,sign] <;> ring
    rw [eq]
    exact ⟨v,c,ps.then_step p₀⟩

/-- After 42 upper periods a live event with no supporting
exterior ancestry has depth at most Δ on either side. -/
theorem shallow (g : Detached A I a ⟨x,t⟩) (e : a+42*A.M.P.upper ≤ t) (d : t ≤ T) (j : Bool) :
    depthAt A x t j ≤ delta := by
  by_contra! k
  obtain ⟨u,c,_⟩ := b.backwards w delta g k (by
    rw [show (delta:Time)*(2*A.M.P.upper) = 42*A.M.P.upper by norm_num [delta]; ring]
    exact e) d
  have y := b.short _ c.here _ g.here
  simp only [add_sub_cancel_left] at y
  cases j <;> simp [sign] at y
end Interior

end
end Gacs.Paper.Seventeen
