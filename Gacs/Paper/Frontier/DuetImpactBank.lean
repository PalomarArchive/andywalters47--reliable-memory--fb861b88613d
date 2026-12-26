module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactInterval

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


namespace Impact
open Seventeen.Locus
variable {O : ℤ} {D : Bool}

/-- Every potential donor in a chain of 43 replacements was
a live nonmember in the same colony before the peak. The
743-pitch path stays entirely inside this one protected strip. -/
theorem Peak.inspected (peak : Peak (g:=g) j o t q i n)
    (atM : Stage.around i 43 m) (floor : 2*j.s.high ≤ a)
    (span : q ≤ a+reachSpan j.s) (past : a+j.s.high < u)
    (lag : u+396019*j.s.high ≤ q) :
    Cradle.Splice.Bank j.A (pitch j o m) o a u := by
  let x := pitch j o n
  let y := pitch j o m
  obtain ⟨base,stock⟩ := peak.stock
  have ctr := peak.zone.interior
  have near := peak.within
  unfold Stage.inside at ctr
  unfold Stage.around at near atM
  obtain ⟨d,D,e⟩ := signed_reach (n:ℤ) m
  have length : d ≤ 743 := by cases D <;> simp [Twelve.sign] at e <;> omega
  have eq : Locus.residue j.A x q = n := by
    have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
    change x - Locus.residue j.A x q*j.s.B = o at base
    apply mul_right_cancel₀ pos.ne'
    unfold x pitch Nineteen.place at base ⊢
    omega
  have path : Locus.Approach j.A o x y q D d := by
    refine ⟨base,?_,?_⟩
    · unfold y x pitch Nineteen.place
      rw [←e];ring
    rw [eq,e];change innerAddr j.s (m:ℤ);unfold innerAddr;omega
  have seen : Sight j.A y D d a q := by
    intro k bound
    let l := ((m:ℤ)-(k:ℤ)*sign D).toNat
    have cast : (l:ℤ) = (m:ℤ)-(k:ℤ)*sign D := by
      unfold l;cases D <;> simp [Twelve.sign] <;> omega
    have close : Stage.around i 1000 l := by
      unfold Stage.around
      cases D <;> simp [Twelve.sign] at cast <;> omega
    have same : y - ((k:ℤ)*sign D)*j.s.B = pitch j o l := by
      unfold y pitch Nineteen.place
      rw [cast];ring
    dsimp only
    rw [same]
    exact peak.zone.band close floor peak.date
  have room : 15000000*j.s.Q+1203*d+15000000*j.s.Q ≤ lossJ j.s := by
    unfold lossJ budgetJ
    rw [show attribUnits = 846302829 by decide]
    have := stockWidth j
    omega
  have charge : oldLag j.s d ≤ 396019*j.s.high := by
    unfold oldLag
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show d*533 ≤ 396019 by omega)) zero_le
  exact (Cradle.Splice.bank (Cradle.Splice.fixed j) (j.table (Sprout.funds j))
    j.orders (realClock j) (actualPurge j) seen span path stock room past
    ((add_le_add_right charge _).trans lag) le_rfl).1
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

