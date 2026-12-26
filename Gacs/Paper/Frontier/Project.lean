module

public import Gacs.Paper.Frontier.Tower
public import Gacs.Paper.Frontier.Toned

/-! Project actual §10 neighborhoods at every scale onto the executable control step, including the physical one-bit mark. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

open Strong (Word Triple)
open Seven (MarkedRule Det Rand attach)
open Control (D S)
variable {s : Level} {k : ℕ}

def mapInput {X Y : Type} (f : X → Y) (i : Ten.Input X) : Ten.Input Y :=
  ⟨f i.center,fun j => f (i.side j),i.adjacent⟩

theorem input_eq {X : Type} {i j : Ten.Input X}
    (a : i.center = j.center) (b : i.side = j.side) (c : i.adjacent = j.adjacent) : i = j := by
  cases i
  cases j
  simp_all

/-- Unit spacing forces adjacency for every visible side of
a clean physical neighborhood. An absent side would be the
bottom alphabet's distinguished bad symbol. -/
theorem unitAdj {X Y : Type} (l : Ten.Alphabet X Y) (b : l.vacancy.vac ∈ l.bad)
    (w : Config ℤ X) (x : ℤ) (g : Ten.clean l (Ten.neighborhood l 1 w x)) (j : Bool) :
    (Ten.neighborhood l 1 w x).adjacent j = decide (l.fits (w x) ((Ten.neighborhood l 1 w x).side j)) := by
  change (Ten.port l 1 w x j).2 = decide (l.fits (w x) (Ten.port l 1 w x j).1)
  by_cases q : ∃ y, Ten.neighbor l 1 w x j y
  · rw [Ten.port,dite_eq_left q]
    have h := q.choose_spec.2.2.1
    have at' : q.choose = Ten.shift x j ((1:ℕ):ℤ) := by
      cases j <;> simp [Ten.nearSide,Ten.shift] at h ⊢ <;> omega
    exact decide_eq_decide.mpr (and_iff_right at')
  have e := g.2 j
  change (Ten.port l 1 w x j).1 ∉ l.bad at e
  rw [Ten.port,dite_eq_right q] at e
  exact (e b).elim

namespace Tower
variable (p : Tower)

def take (n : ℕ) := mapInput (p.cell n)

theorem cleanBase (v : (p.floor 0).S) (h : v ∉ (p.floor 0).L.bad) :
    p.cell 0 v = unpack p.low p.cells v.1 := by
  change Ten.Base p.base.q at v
  rcases v with ⟨w,_|_⟩
  · rfl
  exact (h rfl).elim

/-- A real clean neighborhood produces a Follows certificate,
including the simultaneous result latch. At zero use the physical
word computation. Above zero use the typed tape computation. -/
theorem applied (n : ℕ) (i : Ten.Input (p.floor n).S) (v : (p.floor n).S)
    (h : Ten.produced (p.floor n).L (p.floor n).Tr i v)
    (adj : n = 0 → ∀ j, i.adjacent j = decide (Control.fits True (p.cell n i.center) (p.cell n (i.side j)))) :
    ∃ a, (p.cell n v).2 = Control.put (Control.step (p.lev n) (p.take n i)) a := by
  cases n with
  | zero =>
    let t : Triple (p.q+1) := ((i.side false).1,i.center.1,(i.side true).1)
    have same : p.take 0 i = row p.low p.cells t := by
      have center := p.cleanBase _ h.1.1
      have f : (fun j => p.cell 0 (i.side j)) =
          (fun j : Bool => unpack p.low p.cells (if j then t.2.2 else t.1)) := by
        funext j
        rw [p.cleanBase _ (h.1.2 j)]
        cases j <;> rfl
      exact input_eq center f (funext fun j => (adj rfl j).trans
        (congrArg₂ (fun a b => decide (Control.fits True a b)) center (congrFun f j)))
    have z : v ∉ (p.floor 0).L.bad := by
      have h₂ : v.2 = false := congrArg Prod.snd h.2
      exact fun k => Bool.noConfusion (h₂.symm.trans k)
    rw [p.cleanBase _ z,same]
    exact ⟨_,p.projection i v h⟩
  | succ n =>
    have e : v.2 = Upper.rule (p.slots n) p.program.rules (p.args n) i := h.2
    exact ⟨_,(congrArg Prod.fst e).trans (Upper.rule_head _ _ _ i)⟩

/-- The contact bit of a clean input at the bottom. -/
theorem lowAdj (w : Config ℤ (p.floor 0).S) (x : ℤ)
    (g : Ten.clean (p.floor 0).L (Ten.neighborhood (p.floor 0).L 1 w x)) (j : Bool) :
    (Ten.neighborhood (p.floor 0).L 1 w x).adjacent j =
      decide (Control.fits True (p.cell 0 (w x)) (p.cell 0 ((Ten.neighborhood (p.floor 0).L 1 w x).side j))) := by
  rw [unitAdj (p.floor 0).L rfl w x g j]
  refine decide_eq_decide.mpr ((p.fits_iff 0 (fun h => g.1 h) (fun h => g.2 j h)).trans ?_)
  exact or_congr (and_congr_left fun _ => iff_of_true rfl trivial) Iff.rfl

def inputs (n : ℕ) (w : Config ℤ (p.floor n).S) (x : ℤ) :=
  Ten.neighborhood (p.floor n).L (p.lev n).B w x

/-- The contact bit of a clean input at the bottom, in the form used by `applied`. -/
theorem contact (n : ℕ) (w : Config ℤ (p.floor n).S) (x : ℤ) (g : Ten.clean (p.floor n).L (p.inputs n w x)) :
    n = 0 → ∀ j, (p.inputs n w x).adjacent j =
      decide (Control.fits True (p.cell n (p.inputs n w x).center) (p.cell n ((p.inputs n w x).side j))) := by
  intro low
  subst low
  exact p.lowAdj w x g

theorem physical (n : ℕ) (w : Config ℤ (p.floor n).S) (x : ℤ) (v : (p.floor n).S)
    (h : Ten.produced (p.floor n).L (p.floor n).Tr (p.inputs n w x) v) :
    Control.Follows (Fourteen.ports (Control.alphabet (p.lev n)) (p.take n (p.inputs n w x)))
      (p.cell n v).2 := by
  obtain ⟨a,e⟩ := p.applied n _ _ h (p.contact n w x h.1)
  rw [e]
  exact Control.with_result _ _

end Tower

end
end Gacs.Paper.Frontier
