module

public import Gacs.Paper.Frontier.DuetBarrierFast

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

/-- The real collar centred 44 places to the right of X. -/
structure Band (j : MachineStage g) (dye : Bool) (o X : ℤ) (a w t : Time) : Prop where
  zone : sector j.s o X true
  span : ∀ k ≤ 240, ∀ z ≤ t,
    let y := (ray j.s X true).place k
    Twelve.colony y (atCell j.A ⟨y,z⟩).toHead = o →
    Mature (atCell j.A ⟨y,z⟩) (15000000*j.s.Q) → z ≤ a+reachSpan j.s
  scan : ∀ k ≤ 240, Seventeen.Locus.Column j.A ((ray j.s X true).place k) a t ∧
    ∀ z ∈ Set.Icc a t, viewed j.A ((ray j.s X true).place k) z
  outside : ∀ y, Near j.s X y 500 → Seventeen.Locus.Column j.A y a t ∧
    ∀ z ∈ Set.Icc a t, viewed j.A y z
  zones : ∀ k ≤ 120, sector j.s o ((ray j.s X true).place k) true
  finalRow : ∀ k ≤ 120, Tint.tinted j.A dye o ((ray j.s X true).place k) t
  mark : a+j.s.high < w
  tone : ∀ k ≤ 120, (atCell j.A ⟨(ray j.s X true).place k,w⟩).color = dye

/-- For a short trail the real member path must pay for
a fresh grant at each step, even on a path which doubles back. -/
theorem Trail.cost (path : Trail (g:=g) j dye X p q ρ) (band : Band (g:=g) j dye o X a w t)
    (early : a+j.s.high < p) {n : ℕ}
    (start : p ≤ v) (done : v ≤ t) (span : v ≤ p+11000000000*j.s.high)
    (crossing : (ρ p ≤ i ∧ i ≤ ρ (min v q) ∧ i+n ≤ 44) ∨
      (ρ (min v q) ≤ i ∧ i+n ≤ ρ p ∧ ρ p ≤ 87))
    (cost : loadAt j.fields ⟨(ray j.s X true).place i,v⟩ ≤ n)
    (yes : Tint.tinted j.A dye o ((ray j.s X true).place i) v) : False := by
  have law := j.protocol (Sprout.funds j)
  obtain ⟨r,after,paidFor⟩ : ∃ r, a ≤ r ∧ r+j.s.high < p ∧ p ≤ r+2*j.s.high := by
    have high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
    rcases le_total p (a+2*j.s.high) with small|larger
    · exact ⟨_,le_rfl,early,small⟩
    obtain ⟨b,eq⟩ := exists_add_of_le larger
    refine ⟨a+b,le_self_add,?_,?_⟩ <;> rify at high eq ⊢ <;> linarith only [eq,high]
  have prior := paidFor.1
  have bound := paidFor.2
  clear paidFor
  induction n generalizing i v with
  | _ =>
    have cnt : i ≤ 120 := by omega
    have col := sectionOf (j:=j) (band.scan i (by omega)).1 after done
    obtain ⟨z,day,atZ⟩ := path.cross _ _ le_rfl (le_min start path.order) (min_le_right v q)
      i (by omega)
    have miss := path.blocked z ⟨day.1,day.2.trans (min_le_right _ _)⟩
    rw [atZ] at miss
    have zv := day.2.trans (min_le_left _ _)
    have cost₀ : v ≤ r+reachSpan j.s := by
      have size := reach_modulus j.s
      have wide : 44100*j.s.high ≤ (j.s.Q:Time)*j.s.high :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast size) zero_le
      unfold reachSpan
      rw [mul_assoc]
      rify at wide span bound ⊢
      linarith only [wide,span,bound,NNReal.coe_nonneg j.s.high]
    have broken : ¬Seventeen.Locus.Column.unbroken j.A ((ray j.s X true).place i) r v := by
      intro all
      have live : (atCell j.A ⟨(ray j.s X true).place i,v⟩).kind.live := by rw [yes.1.2];trivial
      have seen := (band.scan i (by omega)).2 z
        ⟨after.trans ((le_self_add.trans prior.le).trans day.1),zv.trans done⟩
      exact firstDead miss ⟨col.old_live all (prior.trans_le day.1) zv law.table live,
        (Tint.old_hue (Cradle.Splice.fixed j) law.table col all (prior.trans_le day.1) zv live
          seen cost₀).trans yes.2⟩
    have lim : v ≤ r+attribSpan j.s := cost₀.trans (add_le_add_right
      (le_self_add.trans (inside_full j.s) : reachSpan j.s ≤ attribSpan j.s) r)
    obtain ⟨u,b,k,grant⟩ := col.broken law.table j.orders (within_J lim) (by
      have prior := law.table.budget.cover
      unfold lossJ at prior
      omega) yes.1 broken
    have next := grant.parent law.table col
    have dir : k = true := by
      have d := (grant.grant.issued (grant.kept b ⟨le_rfl,grant.latest⟩).2 law.heal).2.2.1.2.2.1
      change directionOK k (j.fields.repair _).toActor.toCell at d
      rw [j.fields.actor] at d
      exact band.zone.side cnt col.width next d
    subst k
    have tone : (atCell j.A ⟨Gap15.near j.A ((ray j.s X true).place i) true,u⟩).color = dye :=
      (Cradle.Splice.taken_hue (Cradle.Splice.fixed j) col grant cost₀).trans yes.2
    have after : z < u := lt_of_not_ge fun le => paid grant col cost₀ yes.2 z ⟨le,zv⟩ miss
    have first := day.1.trans_lt (after.trans grant.prior)
    have bound := span.trans_lt (add_lt_add first (beforeRelease j.s))
    have fee := (grant.price col law j.clearClock).resolve_right bound.not_ge
    rw [Sprout.more j X true i] at fee next tone
    first
    | omega
    | rename_i n ih
      have uv := grant.prior.le.trans grant.latest
      have pu := day.1.trans after.le
      refine ih (i:=i+1) pu (uv.trans done) (uv.trans span) ?_ (by omega) ⟨next,tone⟩
      rcases le_total u q with l|l
      · have go := path.bypass (i:=i) pu (le_min uv l) (min_le_right v q)
          (fun r e => paid grant col cost₀ yes.2 r ⟨e.1,e.2.trans (min_le_left _ _)⟩)
        rw [min_eq_left l]
        omega
      · rw [min_eq_right l,path.ends.2]
        rw [min_eq_right (l.trans uv),path.ends.2] at crossing
        omega

end Barrier

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

