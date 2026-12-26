module

public import Gacs.Paper.Uniform.LiveBandActual

/-! §19.7. On the true legal columns each result and random request occupies its full paid window. No Process or final Hold call shares its last tick. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Scalar
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z r : ℕ} {y : Wave.Triple s}

open Pulse Pulse.BusRun

def Alone (q : Task) := ∀ u, q.pending = some u → q = {pending := some u}

theorem alone (w : Visit) (c : Clock) : Alone (w.compute c) := by
  have e (q : Task) (h : q.pending = none) : Alone q := by
    intro u l;rw [h] at l;contradiction
  have f (u : Need) : Alone { pending := some u } := by intro w l;cases l;rfl
  have g (a b : ℕ) : Alone (w.legalize a b) := by
    unfold Visit.legalize
    dsimp only
    split_ifs <;> first | exact f _ | exact e _ rfl
  have a (i j : ℕ) : Alone (w.prepare i j) := by
    unfold Visit.prepare
    dsimp only
    split
    · exact g _ _
    split_ifs <;> first | exact f _ | exact e _ rfl
  have h (n : ℕ) : Alone (w.flags n) := by
    unfold Visit.flags
    dsimp only
    split_ifs <;> first | exact f _ | exact e _ rfl
  unfold Visit.compute
  split_ifs <;> first | exact f _ | exact e _ rfl | exact a _ _ | exact h _

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (md : p.mode = .guarded)

include h md in
theorem schedule (root : Turn.seat s.next x = 0) (start : ℕ)
    (U : ℕ → ℕ → Need) (mn : s.next.compute ≤ start)
    (mx : start+Pulse.fee s.next+2*s.next.Q ≤ s.next.process)
    (ask : ∀ (i : ℕ) (t : ℕ), start ≤ Wave.count s.next i t →
      Wave.count s.next i t < start+Pulse.fee s.next →
      ((visitAt p s i).compute (clock s.next (Wave.count s.next i t))).pending =
        some (U i (Wave.count s.next i t-start))) :
    callsAt v d x start U := by
  intro i b t l u
  let w := visitAt p s i
  have addr : Wave.inside s.next i := ⟨by omega,by omega⟩
  have near := sides _ _ addr
  have due : t < 132*s.next.process := by unfold Wave.count at u;omega
  have cl := (h.sound t (by omega) (Wave.warm (mn.trans l))).clock
  have z := stages s.next
  have lt : Wave.count s.next i t+1 < s.next.process := by omega
  have upper : Wave.count s.next i t+1 < s.next.U := by omega
  refine ⟨cl,BusRun.issue b md root cl (mn.trans l) upper (ne_of_lt lt) ?_⟩
  let Z := (d.site v x t i).blur
  have here : (current Z).head.member = true := decide_eq_true (Seed.member cl _ _)
  have ag : (current Z).head.age = Wave.count s.next i t :=
    (Seed.located cl root addr).2.trans (Nat.mod_eq_of_lt (by omega))
  have vi : Access.visit p Z = w := by
    have a : (current Z).head.addr = i := (Seed.located cl root addr).1
    rw [Access.visit,a];rfl
  change Access.job p Z = _
  rw [Access.job,vi,Visit.issue,ag,ite_eq_right (not_and_of_not_left _ (by
    change ¬s.next.process ≤ Wave.count s.next i t;omega)),ite_eq_left here]
  exact alone w _ _ (ask i t l u)


end
end Gacs.Paper.Uniform.Live.Parity.Scalar
