module

public import Gacs.Paper.Frontier.DuetBarrierBrief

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

/-- The first vacancy on the edge of the band must have reached
the protected digit quickly. In that time the heal counter cannot
have been cleared on any of the 44 required grants. -/
theorem stopAll :
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {i : ℕ} {a w t p q : Time} {ρ : Time → ℕ} {dye : Bool},
    Aisle (g:=g) j o (pitch j o i) a w t → Dyed (g:=g) j dye (pitch j o i) a w →
    700 < i → (i:ℤ)+700 < center j.s → cohort j.r j.h o t →
    w < p → q ≤ t → ¬Trail (g:=g) j dye (pitch j o (i-44)) p q ρ := by
  intro g j o i a w t p q ρ dye patch paint left right row date last path
  let X := pitch j o (i-44)
  have collar := band patch paint left right row
  have early := patch.start.trans date
  have length := path.brief collar date last
  obtain ⟨k,cnt,cross⟩ : ∃ k : ℕ, k ≤ 120 ∧
      ((ρ p ≤ k ∧ k ≤ ρ q ∧ k+43 ≤ 44) ∨
        (ρ q ≤ k ∧ k+43 ≤ ρ p ∧ ρ p ≤ 87)) := by
    have e := path.ends
    rcases e.1 with l|r
    · exact ⟨1,by decide,.inl (by omega)⟩
    exact ⟨44,by decide,.inr (by omega)⟩
  let Y := (Locus.ray j.s X true).place k
  let b := q+127920*j.s.high
  obtain ⟨v,qv,vt,price,on⟩ : ∃ v, q ≤ v ∧ v ≤ t ∧ v ≤ b+4000000000*j.s.high ∧
      Tint.tinted j.A dye o Y v := by
    have entry := collar.finalRow k cnt
    rcases le_total t (b+4000000000*j.s.high) with h|h
    · exact ⟨t,last,le_rfl,h,entry⟩
    have scan₀ : Tint.Slices j.A dye o ((ray j.s X true).place k) true (p+127920*j.s.high) t :=
      fun e g k l => Tint.Tests.of (path.slices collar date cnt e g k l) (Cradle.Splice.fixed j)
    obtain ⟨v,l,r,m⟩ := scan₀.earlier
      (j.protocol (Sprout.funds j)) j.writes j.clearClock j.orders entry (add_le_add_left path.order _) h
    exact ⟨v,le_self_add.trans l.le,r.trans h,r,m⟩
  have span : v ≤ p+11000000000*j.s.high := by
    apply price.trans
    unfold b
    apply le_trans (add_le_add_left (add_le_add_left length _) _)
    rw [add_assoc,add_assoc,←add_mul,←add_mul]
    gcongr;norm_num
  exact path.cost collar early (i:=k) (n:=43) (path.order.trans qv)
    vt span (by rw [min_eq_right qv]; exact cross) (load_bound _ _) on

theorem stop : Stop := by
  intro g j o i a w t p q ρ dye patch paint
  exact stopAll (shorten patch paint) paint

#print axioms stop

end Barrier

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

