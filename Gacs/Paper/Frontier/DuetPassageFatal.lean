module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetPassageKeep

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

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Spine

variable {y : ℤ}

namespace Passage
open Seventeen.Locus

namespace Lane
variable (R : Lane (g:=g) j o x a b)
include R

/-- The switch that ends the life observed at c has a real final
read. It lies at least fifty dwells into the shared observation
interval, even when the member was installed after w. -/
theorem fatal (start : beginRim j.s a ≤ w) (warm : w+100*j.s.high ≤ c)
    (ct : c < t) (done : t ≤ b) (switchAt : switch j.h x t)
    (gone : ¬Seventeen.member j.A x t) (here : belonging j.A o x c)
    (held : ∀ z ∈ Set.Ico c t, Seventeen.member j.A x z) :
    ∃ u v, w ≤ u ∧ u ≤ c ∧ u+50*j.s.high ≤ v ∧ PhysicalRead j.A x v t ∧
      j.dieLeft x v = 1 ∧ ∀ z ∈ Set.Ico u t, belonging j.A o x z := by
  have wc := le_self_add.trans warm
  have aw := le_self_add.trans start
  have ac := aw.trans wc
  have cb := ct.le.trans done
  have arc (z) (h : z ∈ Set.Ico c t) : belonging j.A o x z :=
    stillHere (R.run ac h.1 (h.2.le.trans done)
      (fun _ e => held _ ⟨e.1,e.2.trans_lt h.2⟩)) here
  have ok (z) (h : z ∈ Set.Icc a t) :=
    R.covered.check (.inl rfl) h.1 (h.2.trans done)
  have first (old : ∀ z ∈ Set.Icc w c, belonging j.A o x z) :
      ∃ u v, w ≤ u ∧ u ≤ c ∧ u+50*j.s.high ≤ v ∧ PhysicalRead j.A x v t ∧
        j.dieLeft x v = 1 ∧ ∀ z ∈ Set.Ico u t, belonging j.A o x z := by
    have all (z) (h : z ∈ Set.Ico w t) : belonging j.A o x z := by
      rcases le_total z c with l|l
      · exact old _ ⟨h.1,l⟩
      exact arc _ ⟨l,h.2⟩
    obtain ⟨v,call,m⟩ := outgoing (j:=j) (wc.trans_lt ct)
      (ok _ ⟨ac.trans ct.le,le_rfl⟩) switchAt (fun _ h => (all _ h).2)
    have margin : w+50*j.s.high+j.s.high ≤ c := by
      rw [add_assoc,←add_one_mul]
      exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans warm
    have early : w+50*j.s.high ≤ v := le_of_add_le_add_right (margin.trans (ct.trans call.short).le)
    have wv := le_self_add.trans early
    have low := R.young v ⟨aw.trans wv,call.before.le.trans done⟩ (all _ ⟨wv,call.before⟩)
    exact ⟨w,v,le_rfl,wc,early,call,(low call gone).1,all⟩
  rcases R.story (start.trans wc) cb here with old|⟨p,q,D,born⟩
  · exact first fun _ h => old _ ⟨start.trans h.1,h.2⟩
  rcases le_total q w with before|after
  · exact first fun _ h => born.kept _ ⟨before.trans h.1,h.2⟩
  have all (z) (h : z ∈ Set.Ico q t) : belonging j.A o x z := by
    rcases le_total z c with l|l
    · exact born.kept _ ⟨h.1,l⟩
    exact arc _ ⟨l,h.2⟩
  have qt := born.latest.trans_lt ct
  have aq := aw.trans after
  obtain ⟨v,early,_,read,price,_⟩ := paid_duration (Sprout.funds j)
    born.grant born.change qt switchAt gone
    (fun _ h => ok _ ⟨aq.trans h.1,h.2⟩) (fun _ h => (all _ h).2)
    (fun _ h => R.young _ ⟨aq.trans h.1,h.2.le.trans done⟩ (all _ h))
  exact ⟨q,v,after,born.latest,(add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans early.le,read,price,all⟩

end Lane

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

