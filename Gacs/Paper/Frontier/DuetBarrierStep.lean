module

public import Gacs.Paper.Frontier.DuetBarrierHeld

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

/-- An actual grant blocks the vacancy trail from its read through
the observed membership, even while the installation is pending. -/
theorem paid {d : Bool} (grant : Taken j.A x a t o v b d) (col : Seventeen.Locus.Column j.A x a t)
    (cost : t ≤ a+reachSpan j.s) (tone : (atCell j.A ⟨x,t⟩).color = dye) :
    ∀ z ∈ Set.Icc v t, ¬Blocked (g:=g) j dye x z := by
  have hues (z) (l : z ∈ Set.Icc b t) : (atCell j.A ⟨x,z⟩).color = dye :=
    (Tint.kept_hue (Cradle.Splice.fixed j) col grant cost l).trans tone
  have asleep (up : j.s.n ≠ 0) (q) (l : q ∈ Set.Ico v b) : (atCell j.A ⟨x,q⟩).color = dye := by
    have adj : (seen j.A x v).adjacent d := by
      rcases grant.grant.2.1 with ⟨_,e⟩|⟨_,e⟩
      · exact (explained _ _ _ _ e).2.2.2.2.2.1
      exact (explained _ _ _ _ e).2.2.2.2.2.1
    have one : (atCell j.A ⟨x,v⟩).color = (atCell j.A ⟨Gap15.near j.A x d,v⟩).color :=
      Gacs.Paper.Frontier.Stage.nearby_hue up adj
    have still : (atCell j.A ⟨x,q⟩).color = (atCell j.A ⟨x,v⟩).color :=
      congrArg (fun z => (j.A.F z).color) (grant.grant.2.2.2 q l)
    exact still.trans (one.trans ((Cradle.Splice.granted_hue grant.grant).trans
      (hues b ⟨le_rfl,grant.latest⟩)))
  intro z l
  rcases le_or_gt b z with lz|lz
  · exact livePrecludes (grant.kept z ⟨lz,l.2⟩).2 (hues z ⟨lz,l.2⟩)
  rintro ⟨q,zq,bad,active⟩
  have mem : (j.data x b).kind = .member := (grant.kept _ ⟨le_rfl,grant.latest⟩).2
  rcases lt_trichotomy q b with less|rfl|greater
  · have k := grant.idle (j.protocol (Sprout.funds j)) ⟨l.1.trans zq,less⟩
    exact bad.elim (fun vac => Kind.noConfusion (vac.symm.trans k))
      (fun f => f.2 (asleep f.1 q ⟨l.1.trans zq,less⟩))
  · exact bad.elim (fun vac => Kind.noConfusion (vac.symm.trans mem))
      (fun f => f.2 (hues _ ⟨le_rfl,grant.latest⟩))
  exact Kind.noConfusion ((active b ⟨lz.le,greater⟩).symm.trans mem)

theorem step : Step := by
  intro g j o X a b u t i dye w cnt early length done yes
  have law := j.protocol (Sprout.funds j)
  have ink : Tint.Tests j.A dye o X true a b := .of w (Cradle.Splice.fixed j)
  by_cases whole : Seventeen.Locus.Column.unbroken j.A
      ((Locus.ray j.s X true).place i) (startRim j.s a) t
  · exact held w cnt early length done fun q e =>
      ink.oldMember law cnt.le (early.trans (le_self_add.trans e.1)) e.2 done yes whole
  have col := w.scan cnt.le done
  have lim : t ≤ startRim j.s a+attribSpan j.s :=
    (done.trans w.short).trans (add_le_add (show a ≤ startRim j.s a from le_self_add)
      (le_self_add.trans (inside_full j.s)))
  obtain ⟨v,r,k,grant⟩ := col.broken law.table j.orders (within_J lim) (by
    have prior := law.table.budget.cover
    unfold lossJ at prior
    omega) yes.1 whole
  have cost := ink.soon done
  rcases le_or_gt r (u+j.s.high) with before|later
  · exact held w cnt early length done fun q e =>
      ⟨grant.kept _ ⟨before.trans e.1,e.2⟩,
        (Tint.kept_hue (Cradle.Splice.fixed j) col grant cost ⟨before.trans e.1,e.2⟩).trans yes.2⟩
  have next := grant.parent law.table col
  have dir : k = true := by
    have z := (grant.grant.issued (grant.kept r ⟨le_rfl,grant.latest⟩).2 law.heal).2.2.1
    have d := z.2.2.1
    change directionOK k (j.fields.repair _).toActor.toCell at d
    rw [j.fields.actor] at d
    exact w.geometry.side cnt.le col.width next d
  subst k
  rw [w.back] at next
  have lead := grant.early
  rw [col.high] at lead
  exact ⟨v,(lt_of_add_lt_add_right (later.trans lead)).le,
    grant.prior.le.trans grant.latest,⟨next,(ink.parentHue cnt.le done grant).trans yes.2⟩,
    paid grant col cost yes.2⟩

end Barrier

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

