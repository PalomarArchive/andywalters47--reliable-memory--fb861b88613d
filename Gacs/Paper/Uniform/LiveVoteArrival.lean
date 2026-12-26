module

public import Gacs.Paper.Uniform.LiveWaveCover

/-! §§19.5–7 → §17.2. At each site's own first Process
entry the actual physical result latch equals the marked
control response of the very same upper rule. Auxiliary
storage outside the paid source reads was arbitrary. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Thirteen Seventeen Template Frontier Access
open scoped Classical Template.Eval
noncomputable section

variable (s : Level) {i : ℤ}

def entry (s : Level) (i : ℤ) := Turn.arrival s i 0

theorem entry_date (i : ℤ) : entry s i = date s i s.process := by
  unfold entry Turn.arrival date skew
  omega

theorem arrival (a : inside s i) :
    0 < entry s i ∧
    entry s i < 132*(s.U+s.process) ∧
    reachable s (entry s i - 1) ∧
    Turn.clockAt s i (entry s i - 1) + 1 = s.process ∧
    Turn.clockAt s i (entry s i) = s.process := by
  have j := stages s
  have e := sides s i a
  have u : 0 < s.process := by omega
  have k : s.process < s.U := by omega
  have q : s.Q < s.U := by unfold Level.U; omega
  have f := last_count s i u
  have g := date_count s i s.process
  rw [entry_date]
  change _ ∧ _ ∧ _ ∧ count _ _ _ % s.U + 1 = _ ∧ count _ _ _ % s.U = _
  rw [f,g,Nat.mod_eq_of_lt (show s.process-1 < s.U by omega),Nat.mod_eq_of_lt k]
  unfold date reachable finalBound
  omega

theorem warmEntry (s : Level) (i : ℤ) : 65*s.Q ≤ entry s i - 1 := by
  have := Fabric.available s
  have := stages s
  rw [entry_date]
  unfold date;omega

namespace Colonies
variable {s} {p : Plan} {m : ℕ} {v : Literal p m} {d : Seed s}
    {x : ℤ} {root : Turn.seat s.next x = 0} {y : Triple s}
    (h : Colonies v d)
include h

theorem intact {t : ℕ} (l : t ≤ 132*(s.next.U+s.next.process)) :
    d.intact v t := fun i e => (h.absolute i (e.trans_le l)).clock

theorem decision (j : TwoReads v d root y) (a : inside s.next i) :
    ((d.line v (entry s.next i)) (x+i)).2.1.result =
      Eval.marked (Table.output (machine v) (task y)).1 := by
  obtain ⟨e,t,g,w,_⟩ := arrival s.next a
  let T := entry s.next i - 1
  have u : T < 132*(s.next.U+s.next.process) := by unfold T; omega
  have k := (h.sound T u (by have := stages s.next;have := Fabric.available s.next;unfold reachable at g;omega)).decision (extra m) (suffix m) v.spare (x+i)
  rw [Seed.position root a,ite_eq_left w] at k
  have q := j.panel g (h.intact u.le) a
  rw [← Nat.sub_add_cancel e]
  exact k.trans q

theorem strip (t : ℕ) (e : t < 132*(s.next.U+s.next.process)) (x : ℤ)
    (root : Turn.seat s.next x = 0) :
    Thirteen.full (fun k => (d.line v t (x+(k:ℕ))).2.1.core.val) :=
  (h.absolute t e).clock.full root

end Colonies
end
end Gacs.Paper.Uniform.Live.Desk.Wave

