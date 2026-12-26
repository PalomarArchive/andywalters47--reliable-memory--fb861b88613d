module

public import Cont32.Machine
public import Gacs.Paper.Frontier.Root
public import Gacs.Paper.Control.Inheritance

/-! Theorem 3.2 with one fixed rate matrix, step 1. A move of the automaton never invents a color: the
new color of a site is its own old color or the color of one of its two neighbours. Hence a wrong
color can only come from a move whose rate is zero in the unperturbed matrix. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open Twelve Control
open Strong (Word Triple read)
open Seven (Det attach)
noncomputable section

/-- The color of the next letter of the installed rule is one of the three colors read. -/
theorem next_color (s : Level) (P : Nine.Rules) (p : Uniform.Live.Access.Plan)
    (r : Triple (bits s (Physical.width s)+1)) (j : Bool) :
    read (colorField s (Physical.width s)) (attach (transition s P p r) j) = read (colorField s (Physical.width s)) r.2.1 ∨
    read (colorField s (Physical.width s)) (attach (transition s P p r) j) = read (colorField s (Physical.width s)) r.1 ∨
    read (colorField s (Physical.width s)) (attach (transition s P p r) j) = read (colorField s (Physical.width s)) r.2.2 := by
  set i := row s (Physical.width s) r with hi
  have e : (parse s (Physical.width s) (Det (attach (transition s P p r) j))).1.val =
      Control.put (Control.step s i) (ballot s r p) := congrArg Prod.snd (at_bottom s r P p j)
  have f : Control.Follows (Control.masked i) (Control.put (Control.step s i) (ballot s r p)) :=
    ⟨fun j u => Control.masked_pure i j u,_,rfl⟩
  have full : (Control.put (Control.step s i) (ballot s r p)).kind ≠ .vac := by
    rw [Control.put_kind]; exact filled s _ r
  have old : (Control.masked i).center.2.kind ≠ .vac := (parse s (Physical.width s) (Det r.2.1)).1.property
  simp only [read_color,e]
  rcases f.inherits old full with h|⟨b,on,h⟩
  · exact .inl (funext fun _ => h)
  have side : (Control.masked i).side b = i.side b := by
    unfold Control.masked at on ⊢
    dsimp only at on ⊢
    split at on
    · rename_i l; exact if_pos l.2
    · exact absurd on (by decide)
  rw [side] at h
  cases b
  · exact .inr (.inl (funext fun _ => h))
  · exact .inr (.inr (funext fun _ => h))

end
end Gacs.Paper.Frontier

namespace Strong32
open Gacs.Paper Cont32 Cont32.Machine
open Gacs.Strong (Word Triple Field read line localRow)
open Seven (Paths MarkedRule timeMark attach tick)
noncomputable section

/-- A rule with a color which only passes from site to site. -/
def Passes {q d : ℕ} (Tr : MarkedRule q) (F : Field (q+1) d) : Prop :=
  ∀ (r : Triple (q+1)) (j : Bool), read F (attach (Tr r) j) = read F r.2.1 ∨
    read F (attach (Tr r) j) = read F r.1 ∨ read F (attach (Tr r) j) = read F r.2.2

theorem chip_passes (p : Frontier.Chip) : Passes p.base.tr p.base.color :=
  fun r j => Frontier.next_color p.low p.program.rules p.jobs r j

variable {m q d : ℕ} {Tr : MarkedRule q} (F : Field (q+1) d) (s : Word d)

/-- The shown letter has a wrong color. -/
def bad (w : Paths (bits m q)) (n : ℕ) (x : ℤ) : Prop := read F (out m (w n x)) ≠ s

/-- The shown letter or a stored copy has a wrong color. -/
def tainted (w : Paths (bits m q)) (n : ℕ) (x : ℤ) : Prop :=
  bad F s w n x ∨ read F (code m (w n x)).2.2.1 ≠ s ∨ read F (code m (w n x)).2.2.2 ≠ s

variable {F s} {w : Paths (bits m q)} {n : ℕ} {x : ℤ}

theorem bad.tainted (h : bad F s w n x) : tainted F s w n x := .inl h

/-- A move spoils a clean cell only by copying a bad neighbour, and this is the first move after a wrap. -/
theorem spoiled (pass : Passes Tr F) (t : tick (moves m Tr) x n w) (now : tainted F s w (n+1) x) (old : ¬tainted F s w n x) :
    hand m (w n x) = 0 ∧ ¬bad F s w (n+1) x ∧ (bad F s w n (x-1) ∨ bad F s w n (x+1)) := by
  obtain ⟨j,e⟩ := t
  have o := out_move (m := m) (Tr := Tr) (localRow line w n x) j
  have st := store_move (m := m) (Tr := Tr) (localRow line w n x) j
  rw [← e,center] at o st
  rw [(sides n).1,(sides n).2] at st
  unfold tainted bad at old
  push Not at old
  obtain ⟨a,b,c⟩ := old
  have fine : ¬bad F s w (n+1) x := by
    unfold bad
    push Not
    rw [o]
    split
    · rcases pass ((code m (w n x)).2.2.1,out m (w n x),(code m (w n x)).2.2.2) j with h|h|h
      · exact h.trans a
      · exact h.trans b
      · exact h.trans c
    · exact a
  rcases now with h|h
  · exact absurd h fine
  by_cases z : hand m (w n x) = 0
  · refine ⟨z,fine,?_⟩
    rw [st,if_pos z] at h
    exact h
  · rw [st,if_neg z] at h
    exact absurd h (by push Not; exact ⟨b,c⟩)

/-- One step back along the trace of a wrong color. -/
theorem back_step (pass : Passes Tr F) (l : legal m Tr w x n) (now : tainted F s w (n+1) x) :
    tainted F s w n x ∨ (tick (moves m Tr) x n w ∧ hand m (w n x) = 0 ∧ ¬bad F s w (n+1) x ∧ ¬tainted F s w n x ∧
      (bad F s w n (x-1) ∨ bad F s w n (x+1))) := by
  by_cases old : tainted F s w n x
  · exact .inl old
  rcases l with e|t
  · refine .inl ?_
    unfold tainted bad at now ⊢
    rwa [e] at now
  · obtain ⟨a,b,c⟩ := spoiled pass t now old
    exact .inr ⟨t,a,b,old,c⟩

end
end Strong32
#print axioms Strong32.chip_passes
#print axioms Strong32.back_step
