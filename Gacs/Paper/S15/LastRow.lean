module

public import Gacs.Paper.S15.AgeBarrier

/-! P.154 step 1.1. No current-row
germ assumption is needed if P₂ ends
in a time-increasing step to the right
edge. A horizontal tail is treated as
a separate unresolved possibility. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {a b : Time} {g : Time → OpenGap} {p q i : Event} {ps : List Event}

def lastOnly (p : Event) (ps : List Event) (q : Event) :=
  ∀ i, vertex p ps i → i.t = q.t → i = q

def liveFits (g : Time → OpenGap) (p : Event) (ps : List Event) :=
  ∀ i, vertex p ps i → (atCell A i).kind.live ∧ fitsRight A (g i.t) i

def steadyEdge (g : Time → OpenGap) (a b : Time) :=
  ∀ t ∈ Set.Icc a b, baseAt A (rightPoint (g t) t) = baseAt A (rightPoint (g b) b)

/-- A final row step rules out all
other original vertices at the last date. -/
theorem true_last {j : Event} (h : Chain (routeStep A) p ps j) (e : rowStep A j q) :
    lastOnly p (ps++[q]) q := by
  intro i v k
  change i ∈ (p::ps)++[q] at v
  rcases List.mem_append.mp v with u|u
  · have t := (route_date A h u).2
    have y : j.t < q.t := by rw [e.2.1]; exact lt_add_of_pos_right _ (by norm_num)
    exact False.elim (y.not_ge (k ▸ t))
  exact List.mem_singleton.mp u

/-- At a current sideways or a row
step, both endpoints are live. The
one-vertex case uses the last exposure
candidate's own liveness separately. -/
theorem live_vertex (h : Chain (routeStep A) p ps q) (z : (atCell A q).kind.live)
    (k : vertex p ps i) : (atCell A i).kind.live := by
  induction h with
  | nil q =>
    have t : i = q := by simpa [vertex] using k
    rwa [t]
  | @step p j q ps d _ ih =>
    rcases List.mem_cons.mp k with t|t
    · subst i
      rcases d with d|d
      · exact d.2.2.1
      obtain ⟨_,_,m,_⟩ := d.2
      exact m.1
    exact ih z t

/-- If the original route ends at
the current right edge, common origin
of the earlier edge positions and uncut
motion imply the required fits tests. -/
theorem reaches_from_band (d : Grid A) (w : A.M.B = s.B)
    (h : Chain (withinStep A) p ps q) (l : a ≤ p.t)
    (z : steadyEdge A g a q.t) (v : q.x = (g q.t).r)
    (m : (atCell A q).kind.live) : liveFits A g p ps := by
  have r := weaken h (F := routeStep A) (fun _ _ t => t.1)
  intro i u
  have e := route_date A r u
  have j : rightPoint (g q.t) q.t = q := by
    cases q
    simp_all only [rightPoint]
  refine ⟨live_vertex A r m u,?_⟩
  unfold fitsRight
  rw [z _ ⟨l.trans e.1,e.2⟩,j]
  exact (base_chain A d w h u).symm.trans (base_chain A d w h (last_vertex h))

end
end Gacs.Paper.Fifteen
