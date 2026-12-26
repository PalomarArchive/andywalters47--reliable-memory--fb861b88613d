module

public import Gacs.Paper.S17.RimAngles

/-! G → F. Assign each member to an actual ancestral pitch, with all ingress and price hypotheses proved from the protected short strip. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

variable {j : Bool}

namespace RimTests
variable (w : RimTests A o y j a b) (d : Protocol p) (clk : ClearClock p Boundary.clearDelay)
include w d clk

/-- The delayed assignment cannot clear the cost on any
grant made after the start of this short accounting interval. -/
theorem debit (cnt : i ≤ 120) (done : t ≤ b)
    (e : Taken A ((ray s y j).place i) (startRim s a) t o u v j) :
    levelAt p (ray s y j) i t = levelAt p (ray s y j) (i+1) u+1 := by
  have late : a < v := (le_self_add.trans_lt e.first).trans e.prior
  have price := e.price (w.scan cnt done) d clk
  have no : t < v+(Boundary.clearDelay:Time)*s.low :=
    (done.trans w.span).trans_lt (add_lt_add late (beforeRelease s))
  rw [w.back] at price
  exact price.resolve_right no.not_ge

/-- Construct the complete ancestry in this orientation.
The induction is paid by the load, starting at most one
healing span inward. No choice of globally aligned rows is
used, only the last interruption on the observed column. -/
theorem origin (orders : germOrders A) {n : ℕ}
    (cap : i+n ≤ 120) (first : startRim s a < t) (done : t ≤ b)
    (cost : levelAt p (ray s y j) i t ≤ n)
    (mem : belonging A o ((ray s y j).place i) t) :
    ∃ k, Heir p (ray s y j) o (startRim s a) i t k := by
  induction n generalizing i t with
  | _ =>
    by_cases intact : Column.unbroken A ((ray s y j).place i) (startRim s a) t
    · exact ⟨i,.old first mem intact⟩
    have cnt : i ≤ 120 := by omega
    have scan := w.scan cnt done
    have lim : t ≤ startRim s a + attribSpan s :=
      (done.trans w.short).trans (add_le_add le_self_add (le_self_add.trans (inside_full s)))
    obtain ⟨u,v,k,birth⟩ := scan.broken d.table orders (within_J lim) (by
      have prior := d.table.budget.cover
      unfold lossJ at prior
      omega) mem intact
    obtain rfl := w.fromInside cnt d done birth
    have fixed := birth.fixed
    have price := w.debit d clk cnt done fixed
    have parent := fixed.parent d.table scan
    rw [w.back] at parent
    first
    | omega
    | rename_i n ih
      obtain ⟨q,h⟩ := ih (i:=i+1) (by omega) fixed.first
        (fixed.prior.le.trans (fixed.latest.trans done)) (by omega) parent
      exact ⟨q,.child fixed rfl intact price h⟩

/-- The 75 inner pitches needed at the largest terminal
offset fit, including each supporting line's own receipts. -/
theorem classify (orders : germOrders A)
    (cap : i ≤ 75) (first : startRim s a < t) (done : t ≤ b)
    (mem : belonging A o ((ray s y j).place i) t) :
    ∃ k, Heir p (ray s y j) o (startRim s a) i t k :=
  w.origin d clk orders (n:=healSpan) (by rw [show healSpan=43 by decide]; omega)
    first done (load_bound p _) mem

end RimTests

end
end Gacs.Paper.Seventeen.Locus
