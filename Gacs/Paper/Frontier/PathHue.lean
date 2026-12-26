module

public import Gacs.Paper.Frontier.CradleSheet
public import Gacs.Paper.S17.ArmExtent

/-! §§14.8, 21.4. A grant copies the physical color of the donor and a live cell keeps its color. So all the members on a
path of receipts have the color of its root. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a t u v : Time} {x o : ℤ} {i : ℕ} {j : Bool}

theorem granted_hue (r : Ingress A x u t j) :
    (atCell A ⟨Gap15.near A x j,u⟩).color = (atCell A ⟨x,t⟩).color := by
  have g : ∃ caller, explains (seen A x u) (atCell A ⟨x,t⟩) caller j := by
    rcases r.2.1 with ⟨_,d⟩|⟨_,d⟩
    · exact ⟨_,d⟩
    exact ⟨_,d⟩
  obtain ⟨c,e⟩ := g
  obtain ⟨_,_,hue,_,_,adj,_⟩ := explained _ _ c j e
  have pos : (seen A x u).side j = A.F (A.h (Gap15.near A x j) u) := (location A.M.L A.F adj).2.2
  rw [pos] at hue
  exact hue.symm

theorem taken_hue (stable : Fixed A) (c : Locus.Column A x a t) (e : Taken A x a t o u v j)
    (cost : t ≤ a+reachSpan s) :
    (atCell A ⟨Gap15.near A x j,u⟩).color = (atCell A ⟨x,t⟩).color := by
  refine (granted_hue e.grant).trans ?_
  have live (q : Time) (h : q ∈ Set.Icc v t) : (atCell A ⟨x,q⟩).kind.live := by
    rw [(e.kept q h).2]; trivial
  have av : a < v := e.first.trans_le (le_self_add.trans e.read)
  have o : Occupation A x v t :=
    ⟨c.ground,e.change,e.latest,fun q h => (c.ground.letters _ (live q h)).1,
      fun _ l sw => arm_self _ (c.check _ ⟨av.trans l.1,l.2⟩ sw).2⟩
  obtain ⟨w,wt,k,last,paid,list,test⟩ := o.history
  rw [c.low] at paid
  refine flows stable ⟨k.n,fun i => A.h x (k.t i),congrArg _ k.first,(congrArg _ k.last).trans last,
    dwell_length paid av.le (wt.trans cost),paid.trans (wt.trans le_self_add),?_⟩
  intro i low
  exact ⟨test i low,live _ (list i low.le),live _ (list _ low)⟩

theorem path_hue (stable : Fixed A) {start stop : Event} (d : Locus.Path A a o start stop i)
    (cost : stop.t ≤ a+reachSpan s) : (atCell A start).color = (atCell A stop).color := by
  induction d with
  | root => rfl
  | @extend x u v t n j h c e ih =>
    exact (ih ((le_self_add.trans (e.read.trans e.latest)).trans cost)).trans (taken_hue stable c e cost)

#print axioms path_hue
end
end Gacs.Paper.Frontier.Cradle.Splice
