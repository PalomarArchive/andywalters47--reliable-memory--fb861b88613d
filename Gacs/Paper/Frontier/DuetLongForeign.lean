module

public import Gacs.Paper.Frontier.DuetLongRival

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

theorem Edition.trace (r : Edition (g:=g) j o i a w t) (miss : O ≠ o)
    (fixed : belonging j.A O (pitch j o i) p)
    (centered : |addrAt j.A ⟨pitch j o i,p⟩ - center j.s| < 200)
    {n : ℕ} (near₀ : Near j.s (pitch j o i) x 405) (range : q ∈ Set.Icc w t)
    (yes : belonging j.A O x q) (budget : q < (n:Time)*(j.s.low/4)) : False := by
  let X := pitch j o i
  change |addrAt j.A ⟨X,p⟩ - center j.s| < 200 at centered
  have funds := Sprout.funds j
  induction n generalizing x q with
  | zero => simp at budget
  | succ m ih =>
    have narrow := r.central near₀ range miss yes
    have close : Near j.s X x 400 := by
      have base : x-addrAt j.A ⟨x,q⟩*j.s.B = X-addrAt j.A ⟨X,p⟩*j.s.B :=
        yes.1.trans fixed.1.symm
      refine ⟨addrAt j.A ⟨x,q⟩ - addrAt j.A ⟨X,p⟩,?_,?_⟩
      · rw [abs_lt] at centered narrow
        rw [abs_le]
        omega
      · rw [sub_mul]
        linarith only [base]
    have reach : Near j.s X x 530 := by
      obtain ⟨d,l,h⟩ := close;exact ⟨d,by omega,h⟩
    obtain ⟨u,z,au,early,wz,zq,fee,alive,stamp,_⟩ := r.localSpan reach range
    have view := (r.stretch.sc x (by
      obtain ⟨d,l,h⟩ := close;exact ⟨d,by omega,h⟩)).1
    have ext := sectionOf (j:=j) view au range.2
    have line := sectionOf (j:=j) ext (le_self_add.trans early.le) (le_refl q)
    by_cases full : Seventeen.Locus.Column.unbroken j.A x z q
    · have seen : presentResidue j.A x q (index (atCell j.A ⟨x,q⟩).toHead) :=
        ⟨by rw [yes.2];trivial,rfl⟩
      have all (v) (rangeV : v ∈ Set.Icc z q) : (atCell j.A ⟨x,v⟩).kind.live := by
        by_contra gone
        obtain ⟨b,l,h,sw,off,_⟩ := Seventeen.firstExit
          (P:=fun d => (j.cell d).2.kind.live) j.ground.regular.right
          j.ground.regular.finite (x:=x) rangeV.1 alive gone
        exact off (full _ ⟨l,h.trans rangeV.2⟩ sw)
      have key := (ext.preservedFrom (j.table funds) (.inr all) early zq le_rfl seen).2
      apply miss
      have own := (Twelve.placed x _ (j.data x q).core.property).1 yes.2
      unfold Twelve.colony at stamp
      rw [key] at stamp
      exact yes.1.symm.trans (own.symm.trans stamp)
    have lag : q ≤ z+attribSpan j.s := fee.trans (add_le_add (le_self_add.trans early.le)
      (le_self_add.trans (inside_full j.s)))
    have slack := (j.table funds).budget.safeAge
      (show budgetJ j.s ≤ splitYears + 2*lossJ j.s by unfold lossJ;omega)
    obtain ⟨b,v,d,k⟩ := line.broken (j.table funds) j.orders (within_J lag) slack yes full
    have step := k.read.trans k.latest
    have adj : Near j.s x (Gap15.near j.A x d) 1 := by
      refine ⟨sign d,by cases d <;> decide,?_⟩
      unfold Gap15.near
      rw [line.width]
      cases d <;> simp [sign,Ten.shift,sub_eq_add_neg]
    have bill : b < (m:Time)*(j.s.low/4) := by
      rw [Nat.cast_succ,add_mul,one_mul] at budget
      exact lt_of_add_lt_add_right (step.trans_lt budget)
    exact ih (extend (j:=j) close adj (by decide))
      ⟨wz.trans k.first.le,le_self_add.trans (step.trans range.2)⟩ (k.parent (j.table funds) line) bill

theorem longForeign : LongForeign := by
  intro g j o i a w t q ed date mem
  let x := pitch j o i
  let O := Fifteen.baseAt j.A ⟨x,q⟩
  have yes : belonging j.A O x q := ⟨rfl,mem⟩
  refine ⟨?_,mem⟩
  change O = o
  by_contra miss
  have self : Near j.s x x 405 := ⟨0,by decide,by simp⟩
  have pos : 0 < j.s.low/4 := by have := (limits j.s).2.2.1;positivity
  obtain ⟨n,h⟩ := exists_nat_gt (q/(j.s.low/4))
  exact ed.trace miss yes (ed.central self date miss yes) self date yes ((div_lt_iff₀ pos).mp h)

#print axioms longForeign

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

