module

public import Gacs.Paper.Frontier.DuetRidgeSector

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

/-- A competing member must come from an earlier competing member.
The sector bound keeps *every* such predecessor inside the same collar. -/
theorem pursuit (r : Patch (g:=g) j o X a w t) (miss : O ≠ o)
    (fixed : belonging j.A O X p)
    (centered : |addrAt j.A ⟨X,p⟩ - center j.s| < 200)
    {n : ℕ} (near₀ : Near j.s X x 500) (range : q ∈ Set.Icc w t)
    (yes : belonging j.A O x q)
    (budget : byTime j.s w q n) (slack : stopAt j.s+n < j.s.U-1) : False := by
  have funds := Gap15.affordable (s:=j.s) (room_of_width j.s (Assembly.receiver.room g))
  have widen {y : ℤ} (e : Near j.s X y 500) : Near j.s X y 700 := by
    obtain ⟨l,h,rfl⟩ := e
    exact ⟨l,by omega,rfl⟩
  induction n generalizing x q with
  | zero =>
    have last : q ≤ w := by simpa [byTime] using budget
    exact miss (memberHome r (widen near₀) range
      (fun _ e => (e.1.not_ge (e.2.trans last)).elim) yes)
  | succ m ih =>
    have narrow := central r near₀ range miss yes
    have close : Near j.s X x 400 := by
      have base : x-addrAt j.A ⟨x,q⟩*j.s.B = X-addrAt j.A ⟨X,p⟩*j.s.B :=
        yes.1.trans fixed.1.symm
      refine ⟨addrAt j.A ⟨x,q⟩ - addrAt j.A ⟨X,p⟩,?_,?_⟩
      · rw [abs_lt] at centered narrow
        rw [abs_le]
        omega
      · rw [sub_mul]
        linarith only [base]
    by_cases whole : Seventeen.Locus.Column.unbroken j.A x w q
    · exact miss (memberHome r (widen near₀) range whole yes)
    have c := sectionOf (j:=j) (r.sc x (widen near₀)).1 (le_self_add.trans r.start.le) range.2
    obtain ⟨u,v,d,k⟩ := c.broken (j.table funds) j.orders budget slack yes whole
    have lag := k.read.trans k.latest
    have adj : Near j.s x (Gap15.near j.A x d) 1 := by
      refine ⟨sign d,by cases d <;> decide,?_⟩
      unfold Gap15.near
      rw [c.width]
      cases d <;> simp [sign,Ten.shift,sub_eq_add_neg]
    exact ih (extend (j:=j) close adj (by decide))
      ⟨k.first.le,le_self_add.trans (lag.trans range.2)⟩ (k.parent (j.table funds) c)
      (budget.spend lag) (by omega)

/-- No member from another origin can overwrite the sampled digit. -/
theorem noForeign : NoForeign := by
  intro g j o X a w t r q range act
  let O := Fifteen.baseAt j.A ⟨X,q⟩
  have yes : belonging j.A O X q := ⟨rfl,act⟩
  refine ⟨?_,act⟩
  change O = o
  by_contra miss
  have self : Near j.s X X 500 := ⟨0,by decide,by simp⟩
  have funds := Gap15.affordable (s:=j.s) (room_of_width j.s (Assembly.receiver.room g))
  have budget : q ≤ w+attribSpan j.s :=
    range.2.trans (r.span.trans (add_le_add (le_self_add.trans r.start.le)
      (le_self_add.trans (inside_full j.s))))
  have slack := (j.table funds).budget.safeAge
    (show budgetJ j.s ≤ splitYears + 2*lossJ j.s by unfold lossJ; omega)
  exact pursuit r miss yes (central r self range miss yes) self range yes (within_J budget) slack

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

