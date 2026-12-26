module

public import Gacs.Paper.Frontier.ReceiptPoll

/-! §18.1. A newly installed stamp stays visible across another lower call if that call is early and its ACK has no older source. Repeated equal labels require separate care. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Fourteen Fifteen Seventeen
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {a b w u t v : Time}

/-- A first change before the second lower dwell can only be produced
by the issuer's first call, including under unequal neighboring phases. -/
theorem two (r : MemberRun A x a b) (early : Quick A x a b)
    {p : S → Prop} (low : a ≤ w) (start : switch A.h x w) (initial : p (A.h x w))
    (hold : ∀ ⦃u t⦄, w < u → u ≤ w + A.M.P.lower/16 → Seven.nextSwitch A.h x w t →
      t ≤ b → PhysicalRead A x u t → p (A.h x t))
    (date : w ≤ v) (endAt : v ≤ b) (when' : v < w+2*A.M.P.lower) : p (A.h x v) := by
  by_contra fail
  obtain ⟨t,wt,tv,sw,unset,_⟩ := firstExit r.ground.regular.right r.ground.regular.finite
    (P:=p) date initial fail
  have tail := tv.trans endAt
  have next : Seven.nextSwitch A.h x w t := by
    refine ⟨wt,sw,?_⟩
    intro y d obs
    by_contra! before
    have a₁ := r.separated_calls low d (before.le.trans tail) start obs
    have a₂ := r.separated_calls (low.trans d.le) before tail obs sw
    rw [two_mul,←add_assoc] at when'
    exact (tv.trans_lt when').not_ge ((add_le_add_left a₁ _).trans a₂)
  obtain ⟨u,e,f,h⟩ := call r early low tail start next
  exact unset (hold e f next tail h)

/-- An ACK that was absent at w and appears by w+low/16 comes from
a prior read. Only the standard observation at the peer is needed. -/
theorem priorSource (r : MemberRun A y a b) {ack : S → Prop}
    (low : a ≤ w) (absent : ¬ack (A.h y w)) (date : w ≤ v) (last : v ≤ b)
    (early : v ≤ w + A.M.P.lower/16) (present : ack (A.h y v)) :
    ∃ u t, u < w ∧ w < t ∧ t ≤ v ∧ w < u + A.M.P.upper ∧
      PhysicalRead A y u t ∧ ¬ack (A.h y u) ∧ ack (A.h y t) := by
  have r₀ := r.ground
  obtain ⟨t,wt,tv,sw,first,asYet⟩ := firstExit r₀.regular.right r₀.regular.finite
    (P:=fun z => ¬ack z) date absent (not_not.mpr present)
  obtain ⟨u,z,h,_⟩ := prior r₀.regular.finite (zero_le.trans_lt wt) sw
  have m := max_lt wt h.1
  have active := r.run.occupied _ (low.trans (le_max_left _ _)) (m.le.trans (tv.trans last))
  have before := throughout r₀.regular.right h (le_max_right w u) m
  have previous := asYet _ (le_max_left _ _) m
  rw [before] at active previous
  obtain ⟨d,ud,dt,tn,eq,observed⟩ := observation r₀.tests r₀.regular.right
    r₀.regular.finite z h active (r.tests t ⟨low.trans wt.le,tv.trans last⟩)
  have small : A.M.P.lower/16 < A.M.P.lower/4 := by
    have p := A.M.P.pos
    exact div_lt_div_of_pos_left p (by norm_num) (by norm_num)
  have dw : d < w := by
    by_contra! e
    exact ((add_le_add_left e _).trans (dt.trans (tv.trans early))).not_gt (add_lt_add_right small _)
  refine ⟨d,t,dw,wt,tv,wt.trans tn,⟨dw.trans wt,tn,observed,?_,?_⟩,eq.symm ▸ previous,
    not_not.mp first⟩
  · exact fun z lo hi => (throughout r₀.regular.right h (ud.le.trans lo) hi).trans eq.symm
  exact fun z lo hi changed => hi.not_ge (h.2.2 z (ud.trans lo) changed)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

