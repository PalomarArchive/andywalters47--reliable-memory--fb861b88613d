module

public import Gacs.Paper.Uniform.LiveTiling

/-! §19.5. Instantiate the local trace from the physical
column on an indexed upper level. The first Compute window
requires no claim about the decision or tape contents. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Thirteen Seventeen Template Frontier Access
open scoped Classical Template.Eval
noncomputable section

abbrev Triple (s : Level) := Ten.Input (Upper.Raw s.next (slots Access.fixed s.next))
def task {s : Level} (y : Triple s) : Sample := ⟨s.next,slots Access.fixed s.next,y⟩

namespace Seed
variable {p : Plan} {m : ℕ} (v : Literal p m) {s : Level} (d : Seed s)
  (y : Triple s) {x : ℤ} (root : Turn.seat s.next x = 0)

include root in
def trace : Trace v (task y) where
  row := d.site v x
  level _ _ _ := rfl
  room _ _ _ := le_rfl
  address _ h _ a := (located (d.initialClock v h.le) root a).1
  member _ h i _ := member (d.initialClock v h.le) x i
  clock _ h _ a lo := (located (d.initial v h.le lo) root a).2
  legal _ h i _ := clean (d.initialClock v h.le) x i
  switch t _ i _ := d.previous v x t i
  sides _ h i _ := coupled (d.initialClock v h.le) x i

def intact (T : ℕ) := ∀ t < T, Turn.rowAt d.paint (Turn.Powered.controls (d.line v t)) (d.base+t)

variable {T : ℕ} (hc : reachable s.next T) (ok : d.intact v T)
include hc ok

omit hc in
private theorem atTime (t : ℕ) (h : t < T) (i : ℤ) :
    Eval.Proper Uniform.device (Eval.Buffer Tips) (d.site v x t i) := by
  have good := ok t h
  have active : Boot.live (d.site v x t i) := by
    unfold Boot.live
    rw [member good]; decide
  have g := (Control.with_result (d.site v x t i).old
    (d.site v x t i).old.center.2.result).remains active
  rw [Control.put_kind] at g
  exact ⟨clean good x i,g,active.1,reservedTape _ le_rfl⟩

include root in
theorem kept : Continues (d.trace v y root) T where
  time := hc
  age t h i a lo := (located (ok t h) root a).2.trans
    ((phased a d.period lo).1.trans (Nat.mod_eq_of_lt (count_lt _ _ (through _ (h.le.trans hc.2)))))
  address t h i a := (located (ok t h) root a).1
  proper t h i _ := d.atTime v ok t h i
  output t _ i _ := by
    obtain ⟨g,e⟩ := d.previous v x t i
    change read (d.site v x (t+1) i) = field _ (d.site v x t i)
    rw [e]; rfl
  links t h i _ := coupled (ok t h) x i

end Seed
end
end Gacs.Paper.Uniform.Live.Desk.Wave

