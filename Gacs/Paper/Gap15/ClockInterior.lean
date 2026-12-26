module

public import Gacs.Paper.Gap15.ClockBranch
public import Gacs.Paper.Frontier.Count
public import Gacs.Paper.S17.PaidDate

/-! G · §16.4 → §20.2. Nonterminal extension cells also use the physical March counter. The address, kind and remaining charge are read from the same commitment. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


open Control (Follows cells)
open scoped Control

/-- A cell whose counter runs at every call: a member, or a cell of an arm below the holding age. -/
def calm (x : Cell s) := x.age.val < s.U-2 ∨ x.kind = .member

theorem early_of_calm {n : ℕ} (h : n < s.U-2) : n < s.U-1 :=
  h.trans_le (Nat.sub_le_sub_left (by decide) _)

/-- A calm cell which is not below the last age is a member. -/
theorem calm.body {x : Cell s} (c : calm x) (no : ¬x.age.val < s.U-1) : x.kind = .member :=
  c.resolve_left fun h => no (early_of_calm h)

theorem calm.still {w : Ten.Input (Control.S s)} (c : calm (cells w).center) : ¬Control.armTurn w := by
  intro turn
  rcases c with young|body
  · exact young.ne turn.2.1
  exact Control.member_turn w body turn

theorem open_motion {w : Ten.Input (Control.S s)} {z : Control.D s}
    (h : Follows w z) (l : w.center.2.kind.live) (m : z.kind.live)
    (free : (cells w).center.frozen.val = 0) (high : (cells w).center.age.val < s.U-1) :
    (cells w).center.kind = z.kind ∧ (cells w).center.addr = z.repair.addr ∧
    (shoulderMarch (cells w) w.center.2.marchWait).1.age = z.repair.age ∧
    (z.kind ≠ .germ → calm (cells w).center → (shoulderMarch (cells w) w.center.2.marchWait).2 = z.marchWait) := by
  have stay : Control.continuing w (Control.change w) := ⟨l,h.kind ▸ m⟩
  have count : z.marchWait = if Control.ending w then loaded p₁ else Control.marchClock w := by
    obtain ⟨v,rfl⟩ := h.on m.1
    rw [put_march]
    change (if Control.continuing w (Control.change w) then _ else _) = _
    rw [ite_eq_left stay]
  have out := h.head m.1
  rcases (h.survivor l m).2 with ⟨b,g⟩|⟨f,_,_⟩
  · rw [g] at out
    refine ⟨(congrArg Head.kind out).symm,(congrArg Head.addr out).symm,?_,?_⟩
    · have age := congrArg Head.age out
      change z.repair.age = Control.ageOut w at age
      rw [Control.ageOut,ite_eq_right (fun q => q.2 free),Control.movement,
        Control.marchStep_eq] at age
      exact age.symm
    intro notGerm soft
    have eq := congrArg Head.kind out
    change z.kind = w.center.2.kind at eq
    rw [ite_eq_right b,Control.march_other w (fun k => notGerm (eq.trans k)) soft.still,
      ite_eq_right (fun q => high.ne q.1),Control.movement,Control.marchStep_eq] at count
    exact count.symm
  exact (high.ne f.1).elim

/-- A fixed origin, including both arms. No assumption of
complete membership or even of contiguous occupancy. -/
def resident (r : Reader s L U) (h : History ℤ L.S) (o : ℤ) (i : Event) :=
  (headAt r h i).kind.live ∧ (headAt r h i).kind ≠ .germ ∧
    i.x = o + (headAt r h i).addr.val * (s.B:ℤ)

def interior (x : Cell s) :=
  x.kind.live ∧ x.frozen.val = 0 ∧ 0 < x.age.val ∧ x.age.val < s.U-1 ∧ calm x

def noSplitWait (w : Ten.Input (Cell s)) :=
  ∀ b, w.adjacent b = true → siblings w.center (w.side b) b →
    ¬siblings (plus w.center) (w.side b) b → sameWork w.center (w.side b) b

def eligible (x : Cell s) (same : Prop) :=
  x.kind.live ∧ x.frozen.val = 0 ∧ (0 < x.age.val ∨ same) ∧ x.age.val < s.U-1 ∧ calm x

theorem eligible.input {w : Ten.Input (Cell s)}
    (ok : eligible w.center (noSplitWait w)) : noSplitWait w := by
  rcases ok.2.2.1 with lo|g
  · intro b _ sib _
    have hi := ok.2.2.2.1
    exact sib.2.2.1.resolve_right fun p => by
      rcases p.2 with ⟨_,d,e⟩|⟨_,d,e⟩ <;> omega
  exact g

theorem same_base {o : ℤ} {u : Bool}
    (base : resident r h o j)
    (w : sameWork (headAt r h j) (headAt r h i) u)
    (loc : i.x = j.x+sign u*s.B)
    (sib : siblings (headAt r h j) (headAt r h i) u) :
    resident r h o i := by
  refine ⟨sib.2.1,fun e => base.2.1 (w.2.2.1.mpr e),?_⟩
  rw [w.2.1,add_mul,← add_assoc,← base.2.2,loc]

end
end Gacs.Paper.Frontier
