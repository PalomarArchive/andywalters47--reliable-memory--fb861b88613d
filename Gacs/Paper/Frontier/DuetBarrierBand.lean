module

public import Gacs.Paper.Frontier.DuetBarrierCost

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}
open Fifteen Seventeen
namespace Ridge
variable {x X O Y : ℤ} {D : Bool} {p q : Time}

namespace Barrier
variable {n m : ℕ} {l r : Time}

variable {ρ : Time → ℕ}

/-- A prepared storage pitch. Long histories are allowed. Only
a matching high nonmember must pay the original survey span. -/
structure Aisle (j : MachineStage g) (o X : ℤ) (a w t : Time) : Prop where
  start : a+j.s.high < w
  stop : w ≤ t
  span : ∀ x, Near j.s X x 700 → ∀ z ≤ t, Twelve.colony x (atCell j.A ⟨x,z⟩).toHead = o →
    Mature (atCell j.A ⟨x,z⟩) (15000000*j.s.Q) → z ≤ a+reachSpan j.s
  sc : ∀ x, Near j.s X x 700 →
    Seventeen.Locus.Column j.A x a t ∧ (∀ q ∈ Set.Icc a t, viewed j.A x q) ∧
      (∀ q ∈ Set.Icc a w, (atCell j.A ⟨x,q⟩).kind.live) ∧
      Twelve.colony x (atCell j.A ⟨x,w⟩).toHead = o
  dyed : ∃ dye, Dyed (g:=g) j dye X a w

theorem shorten (p : Patch (g:=g) j o X a w t) (d : Dyed (g:=g) j dye X a w) : Aisle (g:=g) j o X a w t :=
  ⟨p.start,p.stop,fun _ _ _ bound _ _ => bound.trans p.span,p.sc,⟨dye,d⟩⟩

theorem advance (s : Level) (x : ℤ) (k i : ℕ) :
    (ray s ((ray s x true).place k) true).place i = (ray s x true).place (k+i) := by
  simp only [Locus.ray,Nat.cast_add]
  ring

/-- The actual patch includes the 120-pitch collars for all
starts used in the vacancy path. -/
theorem band (patch : Aisle (g:=g) j o (pitch j o i) a w t)
    (paint : Dyed (g:=g) j dye (pitch j o i) a w)
    (left : 700 < i) (right : (i:ℤ)+700 < center j.s) (row : cohort j.r j.h o t) :
    Band (g:=g) j dye o (pitch j o (i-44)) a w t := by
  let x := pitch j o (i-44)
  have place (k : ℕ) : (Locus.ray j.s x true).place k = pitch j o (i-44+k) := by
    simp only [Locus.ray,x,pitch,Nineteen.place,sign,ite_true,Nat.cast_add]
    ring
  have shifted : x = pitch j o i - 44*j.s.B := by
    unfold x pitch Nineteen.place
    rw [Nat.cast_sub (by omega : 44 ≤ i)]
    push_cast;ring
  have arc (k) (l : k ≤ 120) : sector j.s o ((Locus.ray j.s x true).place k) true := by
    rw [place]
    refine ⟨((i-44+k:ℕ):ℤ),rfl,?_,?_⟩
    · unfold Twelve.center at right
      exact ⟨by omega,by omega⟩
    simp only [ite_true];omega
  have sight (y) (near : Near j.s x y 500) := patch.sc y (by
    obtain ⟨e,v,rfl⟩ := near
    have bd := abs_le.mp v
    refine ⟨e-44,abs_le.mpr ⟨by omega,by omega⟩,?_⟩
    rw [shifted];ring)
  have wing (k : ℕ) (small : k ≤ 240) : Near j.s (pitch j o i) ((Locus.ray j.s x true).place k) 700 := by
    refine ⟨(k:ℤ)-44,abs_le.mpr ⟨by omega,by omega⟩,?_⟩
    simp only [Locus.ray,sign,ite_true,shifted];ring
  have law := j.protocol (Sprout.funds j)
  have aw : a ≤ w := le_self_add.trans patch.start.le
  have room : 15000000*j.s.Q+15000000*j.s.Q ≤ lossJ j.s := by
    have := (Twelve.stages j.s).1
    unfold lossJ budgetJ
    rw [show attribUnits=846302829 by decide]
    omega
  have final (k) (l : k ≤ 120) : (atCell j.A ⟨(Locus.ray j.s x true).place k,t⟩).color = dye := by
    have base : belonging j.A o ((Locus.ray j.s x true).place k) t := by
      rw [place]
      exact Sprout.stamped row (by unfold Twelve.center at right;omega)
    rcases patch.stop.eq_or_lt with same|wt
    · rw [←same]
      exact paint.hue _ (wing k (by omega)) w aw le_rfl
    obtain ⟨c,eq⟩ : ∃ c, (atCell j.A ⟨(Locus.ray j.s x true).place k,t⟩).color = c := ⟨_,rfl⟩
    rw [eq]
    by_contra other
    have tests : Tint.Slices j.A c o ((Locus.ray j.s x true).place k) true a t := by
      intro u v start order endAt span
      refine ⟨arc _ l,order,span,?_,?_,?_,Cradle.Splice.fixed j⟩
      · intro m le
        rw [advance]
        have c := (patch.sc _ (wing (k+m) (by omega))).1
        exact {c with
          ready := c.ready.trans start,
          check := fun _ e => c.check _ ⟨start.trans_lt e.1,e.2.trans endAt⟩,
          other := fun side _ e => c.other side _ ⟨start.trans e.1,e.2.trans endAt⟩}
      · intro m le z dates
        rw [advance]
        exact (patch.sc _ (wing (k+m) (by omega))).2.1 z ⟨start.trans dates.1,dates.2.trans endAt⟩
      intro m le z dates
      dsimp only
      rw [advance]
      intro base hue stock
      have near := wing (k+m) (by omega)
      have az : a ≤ z := start.trans (le_self_add.trans dates.1)
      have zt := dates.2.trans endAt
      apply other
      refine hue.symm.trans ?_
      rcases le_total z w with h|h
      · exact paint.hue _ near z az h
      obtain ⟨col,seen,_⟩ := patch.sc _ near
      have cost := patch.span _ near z zt base stock
      have part := col.short zt
      have holds := part.old_unbroken law.table j.orders cost stock
        ((Nat.le_add_right _ _).trans room)
      exact (Tint.old_hue (Cradle.Splice.fixed j) law.table part holds patch.start h stock.live
        (seen w ⟨aw,patch.stop⟩) cost).symm.trans (paint.hue _ near w aw le_rfl)
    obtain ⟨m,le,z,zw,wz,mem⟩ := tests.wall law j.writes j.clearClock j.orders ⟨base,eq⟩ paint.wide wt
    rw [show healSpan=43 by decide] at le
    rw [advance] at mem
    have az : a ≤ z := by
      have gap := paint.wide
      have high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
      rify at gap wz high ⊢
      linarith only [gap,wz,high]
    exact other (mem.2.symm.trans (paint.hue _ (wing (k+m) (by omega)) z az zw))
  refine ⟨?_,fun k small _ done => patch.span _ (wing k small) _ done,?_,fun y near => ⟨(sight y near).1,(sight y near).2.1⟩,arc,?_,
    patch.start,fun k l => paint.hue _ (wing k (by omega)) w aw le_rfl⟩
  · simpa only [ray_zero] using arc 0 (by decide)
  · intro k l
    have seen := sight ((Locus.ray j.s x true).place k) (by
      refine ⟨(k:ℤ),abs_le.mpr ⟨by omega,by omega⟩,?_⟩
      simp [Locus.ray,sign])
    exact ⟨seen.1,seen.2.1⟩
  · intro k l
    refine ⟨?_,final k l⟩
    rw [place]
    exact Sprout.stamped row (by unfold Twelve.center at right;omega)

end Barrier

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

