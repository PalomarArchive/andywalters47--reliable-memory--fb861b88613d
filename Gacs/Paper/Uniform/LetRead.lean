module

public import Gacs.Paper.Uniform.LetStack

/-! I → §§9.6, 9.9, 9.14. One stored token tells the machine
which scalar to read or which operation to perform. Every tag
including the selection marker is read on the tape. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Reader
open Nine Process
open Strong (Triple)
noncomputable section
variable {m q n u : ℕ} {p a : Bits} {c : Context} {x y : Temps}
  {P : Rules} {F : Params} {r : Triple q}

def nextTag := (pop.retain Context).retain Temps
def arms (yes no : Step Temps) := nextTag.branch yes no

theorem Acts.left {f : Step Temps} (h : Acts f m p c a n x y) (other : Step Temps) :
    Acts (arms other f) m p c (false::a) (2+n) x y := by
  intro t e
  rw [List.cons_append] at e ⊢
  have d := ((next_bit (p := p) _ _ e).retain c).retain x
  rw [List.length_cons] at e
  exact d.no (h t (by omega)) _

theorem Acts.right {f : Step Temps} (h : Acts f m p c a n x y) (other : Step Temps) :
    Acts (arms f other) m p c (true::a) (2+n) x y := by
  intro t e
  rw [List.cons_append] at e ⊢
  have d := ((next_bit (p := p) _ _ e).retain c).retain x
  rw [List.length_cons] at e
  exact d.yes (h t (by omega)) _

def pick := nextTag.seq (chooseStep.second (ℕ × Context))
def act : Step Temps :=
  arms (arms (arms (arms pick (update getNumber binaryStep)) (update getNumber addTop))
    (update named addTop)) (update field addTop)

def action (m : ℕ) := 152*m+214

theorem scalar_field (s : Source) (h : Room m F r) (e : fitsSlice m F r s.field)
    (l : List ℕ) (d : l.length ≤ cells) :
    Acts act m p (context P F r) (atom.write (.field s)) (action m)
      ⟨l⟩ ⟨asNat (source r (operand F s))::l⟩ :=
  (((field_run s h e).update (added l _ d)).left _).bound (by unfold action; omega)

theorem scalar_name (i : ℕ) (h : Room m F r) (e : i < F.length)
    (l : List ℕ) (d : l.length ≤ cells) :
    Acts act m p (context P F r) (atom.write (.name i)) (action m)
      ⟨l⟩ ⟨asNat (F[i]?.getD [])::l⟩ :=
  ((((named_run i h e).update (added l _ d)).left _).right _).bound (by unfold action; omega)

theorem scalar_numeral (i : ℕ) (l : List ℕ) (d : l.length ≤ cells) :
    Acts act m p c (atom.write (.numeral i)) (action m) ⟨l⟩ ⟨i::l⟩ :=
  (((((literal i _ _).update (added l _ d)).left _).right _).right _).bound
    (by unfold action; omega)

theorem scalar_combine (i a b : ℕ) (l : List ℕ) (d : (a::b::l).length ≤ cells)
    (e : i ≤ 8) (ha : a < 2^u) (hb : b < 2^u) (hu : 2*u+1 ≤ m) :
    Acts act m p c (atom.write (.combine i)) (action m)
      ⟨a::b::l⟩ ⟨Nine.arithmetic a b i::l⟩ := by
  have h : Acts (update getNumber binaryStep) m p c (number.write i)
      (20*m+9+1+(24*m+77)+2) ⟨a::b::l⟩ ⟨Nine.arithmetic a b i::l⟩ := by
    intro t z
    have hf := literal_fit i (show (number.write i).length ≤ m by rw [List.length_append] at z; omega)
    exact (literal i p c).update (binaryStep_run l i a b d e hf ha hb hu) t z
  exact ((((h.left _).right _).right _).right _).bound (by unfold action; omega)

theorem scalar_choose (v a b : ℕ) (l : List ℕ) (d : (v::a::b::l).length ≤ cells)
    (e : v < 2^m) :
    Acts act m p c (atom.write .choose) (action m)
      ⟨v::a::b::l⟩ ⟨(if v = 0 then b else a)::l⟩ := by
  have h : Acts pick m p c [false] 5 ⟨v::a::b::l⟩ ⟨(if v = 0 then b else a)::l⟩ := by
    intro t z
    have h := ((next_bit (p := p) false t z).retain c).retain (Temps.mk (v::a::b::l))
    exact h.seq ((chooseStep_run l v a b d e).second _)
  exact ((((h.right _).right _).right _).right _).bound (by unfold action; omega)

end
end Gacs.Paper.Uniform.Reader
