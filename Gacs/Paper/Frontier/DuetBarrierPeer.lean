module

public import Gacs.Paper.Frontier.DuetBarrierGoal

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

/-- A real inward sibling on the left rim must be a member
of the same body once old nonmembers are excluded. -/
theorem toward (w : RimTests j.A o X true a b) (cnt : i < 120)
    (start : beginRim j.s a ≤ t) (done : t ≤ b)
    (act : Tint.tinted j.A dye o ((ray j.s X true).place i) t)
    (gap : ¬Tint.tinted j.A dye o ((ray j.s X true).place (i+1)) t) :
    anyExposed (j.fields.input (Fields.nearby (A:=j.A) ((ray j.s X true).place i) t)) := by
  obtain ⟨act,tone⟩ := act
  let r := Locus.ray j.s X true
  have hot := (geared j.s a).trans_le start
  have late := (warmRim j.s a).1.trans hot
  have real (n : ℕ) (l : n ≤ 120) (live : (atCell j.A ⟨r.place n,t⟩).kind.live) :
      Twelve.legal (atCell j.A ⟨r.place n,t⟩).toHead :=
    (w.columns n l).legal (j.table (Sprout.funds j)) (by rw [(w.columns n l).high];exact late)
      live (w.see n l _ ⟨le_self_add.trans late.le,done⟩)
  have edge : ¬endCell true (atCell j.A ⟨r.place i,t⟩).toHead := by
    obtain ⟨g₀,d,_,e⟩ := w.geometry
    have eq := matchPitch (c:=atCell j.A ⟨r.place i,t⟩) d act.1 ((i:ℤ)*sign true) rfl
    simp only [ite_true,Twelve.center] at e
    have inner := (w.geometry.inner cnt.le act).1
    change 0 ≤ (atCell j.A ⟨r.place i,t⟩).addr.val ∧ _ at inner
    change (atCell j.A ⟨r.place i,t⟩).addr.val % _ ≠ _
    rw [Int.emod_eq_of_lt inner.1 inner.2]
    simp only [Twelve.endAddr,ite_true,sign] at eq ⊢
    omega
  rcases pressure_or_bond j.fields act edge with h|⟨bond,_⟩
  · exact h
  rw [w.back] at bond
  have hue : (atCell j.A ⟨r.place (i+1),t⟩).color = dye := by
    have eq : (atCell j.A ⟨r.place i,t⟩).color = (atCell j.A ⟨r.place (i+1),t⟩).color := bond.2.2.2.1
    exact eq.symm.trans tone
  have adj := real _ cnt.le bond.1
  have peer := real _ cnt bond.2.1
  have pos : r.place (i+1) = neighborSite j.s (r.place i) true := by
    simp [Locus.ray,r,neighborSite,sign];ring
  have aligned : Twelve.colony (r.place (i+1)) (atCell j.A ⟨r.place (i+1),t⟩).toHead = o := by
    refine Eq.trans ?_ (((placed _ _ adj).1 act.2).trans act.1)
    have h := (adjacent_colony (r.place i) _ _ _).mpr ((same_colony bond).mpr edge)
    rw [←pos] at h
    exact h.symm
  have good := (crossing_peer act.2 adj peer edge bond).resolve_right
    (w.older _ cnt t ⟨hot.le,done⟩ aligned)
  exact (gap ⟨⟨((placed _ _ peer).1 good).symm.trans aligned,good⟩,hue⟩).elim

end Barrier

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

