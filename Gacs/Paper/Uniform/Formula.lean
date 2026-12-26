module

public import Gacs.Paper.Uniform.WidthTags

/-! I → §§9.6, 9.9. Local expressions denote a finite list
of temporary scalar values. Binary operands are listed in
reverse evaluation order so their values occupy a pair of
adjacent registers. Every field sees the original triple. -/

@[expose] public section

namespace Gacs.Paper.Uniform
open Nine
open Strong (Triple)
noncomputable section

inductive Expr
  | field (s : Source)
  | name (i : ℕ)
  | numeral (n : ℕ)
  | op (i : ℕ) (a b : Expr)
  | choose (c a b : Expr)

namespace Expr
variable {q : ℕ}

def code : Expr → List Nine.Atom
  | .field a => [.field a]
  | .name i => [.name i]
  | .numeral n => [.numeral n]
  | .op i a b => b.code ++ a.code ++ [.combine i]
  | .choose c a b => b.code ++ a.code ++ c.code ++ [.choose]

def read (F : Params) (r : Triple q) : Expr → ℕ
  | .field s => asNat (source r (operand F s))
  | .name i => asNat (F[i]?.getD [])
  | .numeral n => n
  | .op i a b => Nine.arithmetic (a.read F r) (b.read F r) i
  | .choose c a b => if c.read F r = 0 then b.read F r else a.read F r

theorem translated (t : Expr) (F : Params) (r : Triple q) (s : List ℕ) :
    t.code.foldl (binding F r) s = t.read F r :: s := by
  induction t generalizing s with
  | op i a b ha hb => simp only [code,List.foldl_append,hb,ha,read]; rfl
  | choose c a b hc ha hb => simp only [code,List.foldl_append,hb,ha,hc,read]; rfl
  | _ => rfl

theorem computed (t : Expr) (F : Params) (r : Triple q) :
    localValue F r t.code = t.read F r := by rw [localValue,translated]; rfl

/-- Maximum simultaneous temporaries, including this result. -/
def height : Expr → ℕ
  | .op _ a b => max b.height (a.height+1)
  | .choose c a b => max (max b.height (a.height+1)) (c.height+2)
  | _ => 1

def uses (valid : Source → Prop) (F : Params) : Expr → Prop
  | .field s => valid s
  | .name i => i < F.length
  | .numeral _ => True
  | .op i a b => i ≤ 8 ∧ a.uses valid F ∧ b.uses valid F
  | .choose c a b => c.uses valid F ∧ a.uses valid F ∧ b.uses valid F

theorem uses.mono {f g : Source → Prop} {F : Params} {t : Expr}
    (h : t.uses f F) (e : ∀ s, f s → g s) : t.uses g F := by
  induction t with
  | field s => exact e s h
  | numeral _ | name _ => exact h
  | op _ _ _ u v => exact ⟨h.1,u h.2.1,v h.2.2⟩
  | choose _ _ _ w u v => exact ⟨w h.1,u h.2.1,v h.2.2⟩

/-- Charge a full input-width margin for each atom, plus
enough for the binary width of every named literal. -/
def charge : Nine.Atom → ℕ
  | .numeral n => n.log2+1
  | _ => 1

def weight (xs : List Nine.Atom) := (xs.map charge).sum

@[simp] theorem op_weight (i : ℕ) (a b : Expr) :
    weight (op i a b).code = weight b.code + weight a.code + 1 := by
  simp [weight,code,charge,add_assoc]

@[simp] theorem choose_weight (c a b : Expr) :
    weight (choose c a b).code = weight b.code + weight a.code + weight c.code + 1 := by
  simp [weight,code,charge,add_assoc]

theorem positive (a : Expr) : 0 < weight a.code := by
  cases a <;> simp [weight,code,charge]

private theorem lower (a b x y : ℕ) (h : a < 2^x) (k : b < 2^y) (i : ℕ) :
    Nine.arithmetic a b i < 2^(y+x+1) := by
  have u := Nat.pow_le_pow_right (n := 2) (by decide) (show x ≤ y+x by omega)
  have v := Nat.pow_le_pow_right (n := 2) (by decide) (show y ≤ y+x by omega)
  have p : a*b < 2^(y+x) := by
    rw [Nat.add_comm y,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt h k
  rw [pow_succ]
  have d := Nat.div_le_self a b
  have m := Nat.mod_le a b
  have w : bitWidth a ≤ x := Process.length_bound h
  have z := (Nat.pow_le_pow_right (n := 2) (by decide) w).trans u
  have j : bitWidth a < 2^(y+x) := (w.trans_lt Nat.lt_two_pow_self).trans_le u
  have k : (a.testBit b).toNat ≤ 1 := by cases a.testBit b <;> decide
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | _+9 => simp only [Nine.arithmetic]; omega

private theorem size_bound {F : Params} {s : Bits} (e : s ∈ F) :
    s.length ≤ (Process.directory F).length := by
  induction F with
  | nil => contradiction
  | cons t F ih =>
    rw [Process.dir_size]
    rcases List.mem_cons.mp e with h|h
    · subst s; omega
    specialize ih h; omega

theorem read_lt (a : Expr) (F : Params) (r : Triple q) (z : ℕ)
    (qz : q ≤ z) (nz : (Process.directory F).length ≤ z) (pos : 0 < z) :
    a.read F r < 2^(weight a.code * z) := by
  induction a with
  | field s =>
    change asNat _ < 2^(1*z)
    rw [one_mul]
    exact Process.word_fits _ (by
      simp only [source,bits,List.length_take,List.length_drop,List.length_ofFn]; omega)
  | name i =>
    change asNat (F[i]?.getD []) < 2^(1*z)
    rw [one_mul]
    apply Process.word_fits
    cases e : F[i]? with
    | none => simp
    | some s =>
      exact (size_bound (List.mem_of_getElem? e)).trans nz
  | numeral n =>
    change n < 2^((n.log2+1)*z)
    exact (Nat.lt_log2_self).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ pos))
  | op i a b ha hb =>
    rw [read,op_weight,add_mul,add_mul,one_mul]
    exact (lower _ _ _ _ ha hb i).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  | choose c a b _ ha hb =>
    rw [read,choose_weight,add_mul,add_mul,add_mul]
    split
    · exact hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    exact ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

end Expr
end
end Gacs.Paper.Uniform
