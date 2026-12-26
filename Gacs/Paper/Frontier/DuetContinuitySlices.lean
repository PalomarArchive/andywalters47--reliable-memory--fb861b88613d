module

public import Gacs.Paper.Frontier.DuetContinuityCharge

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

variable {τ : ℕ → Time}

/-- A loss at a single original position already bars surviving
old stock on the 120 inward pitches after its propagation time. -/
theorem Line.slices (m : Line (g:=g) j o x D a t p q τ) :
    Slices j.A o x D (q+63960*j.s.high) t := by
  intro h v start order end' len
  have fund := Gap15.affordable (s:=j.s) (room_of_width j.s (Assembly.receiver.room g))
  have loss := m.allDates 0 (by decide)
  have past : a ≤ h :=
    (le_self_add.trans m.floor.le).trans (loss.1.trans (loss.2.trans (le_self_add.trans start)))
  refine ⟨m.direct,order,len,?_,?_,?_⟩
  · intro k cnt
    have c := (m.scan k cnt).1
    exact {c with
      ready := c.ready.trans past
      check := fun _ e => c.check _ ⟨past.trans_lt e.1,e.2.trans end'⟩
      other := fun side _ e => c.other side _ ⟨past.trans e.1,e.2.trans end'⟩}
  · intro k cnt z on
    exact (m.scan k cnt).2 z ⟨past.trans on.1,on.2.trans end'⟩
  intro k cnt z on Z base stock
  have off : ¬Seventeen.Locus.Column.unbroken j.A x a (τ 0) := by
    simpa only [ray_zero] using m.disturbed 0 (by decide)
  have ok (n : ℕ) :
      x - ((n:ℤ)*sign (!D))*j.s.B = (ray j.s x D).place n := by
    cases D <;> simp [Locus.ray,sign]
    ring
  have sight : Sight j.A x (!D) k a t := by
    intro n small
    rw [ok n]
    exact m.scan n (small.trans cnt)
  have approach₀ : Locus.Approach j.A o Z x z (!D) k := by
    obtain ⟨l,eq,in₀,_⟩ := m.direct
    have first : Z - Locus.residue j.A Z z*j.s.B = o := base
    have whereZ : x - ((k:ℤ)*sign (!D))*j.s.B = Z := ok k
    refine ⟨base,by linarith only [whereZ],?_⟩
    suffices same : Locus.residue j.A Z z+(k:ℤ)*sign (!D) = l from same.symm ▸ in₀
    apply mul_right_cancel₀ (show (j.s.B:ℤ) ≠ 0 by
      exact_mod_cast (limits j.s).2.1.ne')
    rw [add_mul]
    linarith only [first,eq,whereZ]
  have room : 15000000*j.s.Q+1203*k+15000000*j.s.Q ≤ lossJ j.s := by
    have := (stages j.s).1
    unfold lossJ budgetJ
    rw [show attribUnits=846302829 by decide]
    omega
  have wait : τ 0+oldLag j.s k ≤ z :=
    (add_le_add loss.2 (lag120 j.s cnt)).trans (start.trans (le_self_add.trans on.1))
  have time := m.floor.trans_le loss.1
  have ink := Cradle.Splice.bank (Cradle.Splice.fixed j) (j.table fund) j.orders
    (realClock j) (actualPurge j) sight m.span approach₀ stock room time wait (on.2.trans end')
  have old := (ink.1 (τ 0) time le_rfl).1
  have here := (m.scan 0 (by decide)).1
  rw [ray_zero] at here
  have closing := (le_self_add.trans wait).trans (on.2.trans end')
  exact off ((here.short closing).old_unbroken (j.table fund) j.orders (closing.trans m.span) old le_rfl)

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

