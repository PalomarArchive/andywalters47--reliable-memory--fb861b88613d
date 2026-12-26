module

public import Gacs.Paper.Uniform.LetRead

/-! I → §9.9. Temporary expressions are interpreted by *one*
token loop. Concatenation adds the charges and preserves the
untouched lower temporaries. No code is compiled into the cells. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Reader
open Nine Process
open Strong (Triple)
noncomputable section
variable {m q n u z : ℕ} {p : Bits} {c : Context} {x y w : List ℕ}
  {P : Rules} {F : Params} {r : Triple q} {s t : List Nine.Atom}

def runsCode (m : ℕ) (p : Bits) (c : Context) (s : List Nine.Atom) (x y : List ℕ) :=
  ∀ t (w : Temps) k, Acts (each act) m p c (writeMany atom t) k ⟨y⟩ w →
    Acts (each act) m p c (writeMany atom (s ++ t))
      (s.length*(action m + 5)+k) ⟨x⟩ w

theorem runsCode.pair (h : runsCode m p c s x y) (e : runsCode m p c t y w) :
    runsCode m p c (s ++ t) x w := by
  intro d v k r
  rw [List.append_assoc,List.length_append,add_mul,add_assoc]
  exact h _ _ _ (e _ _ _ r)

theorem singleCode {a : Nine.Atom} (h : Acts act m p c (atom.write a) (action m) ⟨x⟩ ⟨y⟩) :
    runsCode m p c [a] x y := by
  intro d v k r
  simp only [List.length_singleton,one_mul]
  exact h.more r

def expression : Reader ℕ :=
  map (starting (each act) (fun _ => false)) (fun row : Row => row 0)

def budget (F : Params) (q : ℕ) := (directory F).length + q + 1

theorem code_run (h : Room m F r) (hu : 2*u+1 ≤ m) (v : Expr)
    (valid : v.uses (fun s => fitsSlice m F r s.field) F)
    (size : Expr.weight v.code * budget F q ≤ u)
    (d : List ℕ) (l : d.length + v.height ≤ cells) :
    runsCode m p (context P F r) v.code d (v.read F r :: d) := by
  have val (a : Expr) (e : Expr.weight a.code * budget F q ≤ u) : a.read F r < 2^u :=
    (a.read_lt F r (budget F q) (by unfold budget; omega)
      (by unfold budget; omega) (by unfold budget; omega)).trans_le
      (Nat.pow_le_pow_right (by decide) e)
  induction v generalizing d with
  | field a =>
    exact singleCode (scalar_field a h valid d (by omega))
  | name i =>
    exact singleCode (scalar_name i h valid d (by omega))
  | numeral n =>
    exact singleCode (scalar_numeral n d (by omega))
  | op i a b ha hb =>
    rw [Expr.op_weight,add_mul,add_mul] at size
    rw [Expr.height] at l
    have x := val a (by omega)
    have y := val b (by omega)
    have b₀ := hb valid.2.2 (by omega) d (by omega)
    have a₀ := ha valid.2.1 (by omega) (b.read F r::d) (by rw [List.length_cons]; omega)
    have k : 1 ≤ a.height := by cases a <;> simp [Expr.height]
    exact (b₀.pair a₀).pair (singleCode (scalar_combine i _ _ d
      (by simp only [List.length_cons]; omega) valid.1 x y hu))
  | choose g a b hg ha hb =>
    rw [Expr.choose_weight,add_mul,add_mul,add_mul] at size
    rw [Expr.height] at l
    have x : g.read F r < 2^m := (val g (by omega)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
    have b₀ := hb valid.2.2 (by omega) d (by omega)
    have a₀ := ha valid.2.1 (by omega) (b.read F r::d) (by rw [List.length_cons]; omega)
    have g₀ := hg valid.1 (by omega) (a.read F r::b.read F r::d)
      (by simp only [List.length_cons]; omega)
    have k : 1 ≤ g.height := by cases g <;> simp [Expr.height]
    exact ((b₀.pair a₀).pair g₀).pair (singleCode (scalar_choose _ _ _ d
      (by simp only [List.length_cons]; omega) x))

/-- Exact local computation; no condition on a successful branch
or on a proposed answer. -/
theorem expression_run (h : Room m F r) (v : Expr)
    (valid : v.uses (fun s => fitsSlice m F r s.field) F)
    (size : 2*(Expr.weight v.code * budget F q)+1 ≤ m)
    (l : v.height ≤ cells) :
    Reads expression m p (context P F r) ((many atom).write v.code)
      (v.code.length*(action m+5)+4) (localValue F r v.code) := by
  have t := code_run (P := P) (p := p) h size v valid le_rfl [] (by simpa)
  have d := t [] _ _ (stop _ _)
  rw [List.append_nil] at d
  have k : ∀ i, (fun _ : Fin cells => false) = digit (Temps.mk []) i := by
    intro i; funext j
    change false = (([] : List ℕ)[j.val]?.getD 0).testBit i
    simp
  rw [Expr.computed]
  exact (d.start _ k).map _ (fun _ => rfl)

end
end Gacs.Paper.Uniform.Reader
