module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetAnchorStep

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

theorem earnedExact (s : Level) (a : Time) (n : ℕ) :
    earned s a n = a+(4+n*3200500)*s.high := by
  induction n with
  | zero => simp [earned,beginRim]
  | succ n ih =>
    rw [earned,ih]
    push_cast
    ring

/-- Whenever an outer member is continuously present through
one marking interval, its inward neighbor was already there and
already connected at the beginning of that interval. -/
theorem inward (W : Window (g:=g) j o a t) (aim : aimed j.s o x D 64)
    (early : a+6600000000*j.s.high ≤ v)
    (late : v+3200500*j.s.high ≤ a+9500000000*j.s.high)
    (held : ∀ z ∈ Set.Icc v (v+3200500*j.s.high), belonging j.A o x z) :
    joining (g:=g) j o x D v := by
  have bound : v+3200500*j.s.high ≤ a+11000000000*j.s.high :=
    late.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have cap : v+3200500*j.s.high ≤ a+14000000000*j.s.high :=
    bound.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have av := le_self_add.trans early
  have on : a ≤ v+3200500*j.s.high := av.trans le_self_add
  have L := aim.laneAt W le_rfl on cap
  have R := aim.next.laneAt W le_rfl on cap
  obtain ⟨c,atC,before,peer,_⟩ := meet L R av le_rfl le_rfl
    (fun z h => aim.notEnd (held z h)) held
  have paid := anchorStep (n:=43) W (before.trans bound) aim peer (load_bound j.fields _)
  have ok : earned j.s a (43+1) ≤ v := by
    rw [earnedExact]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans early
  exact paid v ⟨ok,le_self_add.trans atC⟩ (held v ⟨le_rfl,le_self_add⟩)

theorem aimed.less (h : aimed j.s o x D n) (d : i ≤ n) : aimed j.s o x D i := by
  obtain ⟨k,pos,on,e⟩ := h
  exact ⟨k,pos,on,by cases D <;> simp only [Bool.false_eq_true,ite_true,ite_false] at e ⊢ <;> omega⟩

/-- Expand an existing full wing by one pitch, using the inward
implication at every continuous time along the wing. -/
theorem aimed.prev (h : aimed j.s o x D n) (neg : ¬aimed j.s o x D 200) :
    aimed j.s o (near j.A x (!D)) D (n+1) := by
  obtain ⟨k,eq,on,side⟩ := h
  have out (e : if D then k+200 ≤ Twelve.center j.s else Twelve.center j.s+200 ≤ k) :=
    neg ⟨k,eq,on,by simpa using e⟩
  refine ⟨k+sign (!D),by rw [offsetPitch,eq,add_mul,add_assoc],?_⟩
  have := reach_modulus j.s
  cases D <;> simp [sign,Twelve.center,innerAddr] at side on out ⊢ <;> omega

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

