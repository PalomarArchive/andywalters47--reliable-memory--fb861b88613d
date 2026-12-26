module

public import Gacs.Paper.Uniform.Shifts

/-! I → §9.14 and §19.5. Traverse the self-delimiting serialized
parameter block. The same physical block is retained for reuse
by the instruction loop. A lookup is charged through the selected
parameter, without storing a table of offsets. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Process
open Nine
noncomputable section
variable {m : ℕ} {p : Bits}

def directory (F : Params) := parameters.write F

@[simp] theorem directory_nil : directory [] = [false] := rfl
theorem directory_cons (s : Bits) (F : Params) :
    directory (s::F) = true::(spelled s ++ directory F) := rfl

theorem dir_size (s : Bits) (F : Params) :
    (directory (s::F)).length = 2*s.length+2+(directory F).length := by
  rw [directory_cons,List.length_cons,List.length_append,spelled_length]; omega

theorem dir_bound (F : Params) : F.length+1 ≤ (directory F).length := by
  induction F with
  | nil => exact le_rfl
  | cons b s ih => rw [dir_size,List.length_cons]; omega

theorem read_number (n : ℕ) (tail : Bits) (e : (number.write n ++ tail).length ≤ m) :
    readString.Run m p (asNat (number.write n ++ tail)) (20*(n.log2+1)+9)
      (asNat tail,n) false := by
  have r := read_string (p := p) (digits n) tail e
  rw [digits_value] at r
  have k : (digits n).length = n.log2+1 := List.length_ofFn
  rw [k] at r; exact r

def consume : Process ℕ ℕ :=
  pop.branch ((readString.port Prod.fst).seq (keep _ true)) (keep _)

/-- Position the cursor on the first raw argument, after
consuming the very last parameter delimiter. -/
theorem directory_end (F : Params) (tail : Bits) (e : (directory F ++ tail).length ≤ m) :
    consume.loop.Run m p (asNat (directory F ++ tail)) (12*(directory F).length)
      (asNat tail) false := by
  induction F with
  | nil =>
    have z := next_bit (p := p) false tail e
    exact ((z.no (keeps _ false) _).last).bound (by decide)
  | cons s F ih =>
    rw [dir_size,directory_cons,List.cons_append,List.append_assoc] 
    rw [directory_cons,List.cons_append,List.append_assoc] at e
    have t := next_bit (p := p) true _ e
    rw [List.length_cons] at e
    have r : (readString.port Prod.fst).Run m p (asNat (spelled s ++ (directory F ++ tail)))
        (20*s.length+9) (asNat (directory F ++ tail)) false :=
      (read_string s (directory F ++ tail) (by omega)).port _ (fun _ => rfl)
    have a := t.yes (r.seq (keeps _ true)) (keep _)
    rw [List.length_append] at e
    exact (a.more (ih (by omega))).bound (by omega)

def item := pop.seq readString

theorem read_item (s : Bits) (F : Params) (tail : Bits)
    (e : (directory (s::F) ++ tail).length ≤ m) :
    item.Run m p (asNat (directory (s::F) ++ tail)) (20*s.length+11)
      (asNat (directory F ++ tail),asNat s) false := by
  rw [directory_cons,List.cons_append,List.append_assoc] at e ⊢
  have t := next_bit (p := p) true _ e
  rw [List.length_cons] at e
  exact (t.seq (read_string _ _ (by omega))).bound (by omega)

def omitItem : Process ℕ ℕ := item.port Prod.fst

theorem rewind (F : Params) (tail : Bits) (i : ℕ) (index : i ≤ F.length)
    (e : (directory F ++ tail).length ≤ m) :
    omitItem.Rounds m p i (asNat (directory F ++ tail)) (12*(directory F).length)
      (asNat (directory (F.drop i) ++ tail)) := by
  induction i generalizing F with
  | zero =>
    rw [List.drop_zero]
    have u := dir_bound F
    exact Run.bound (empty _ _) (by omega)
  | succ i ih =>
    cases F with
    | nil => simp at index
    | cons s F =>
      have u := dir_bound (s::F)
      have v := read_item (p := p) _ _ _ e
      have r : omitItem.Run m p (asNat (directory (s::F) ++ tail)) (20*s.length+11)
          (asNat (directory F ++ tail)) false := v.port _ (fun _ => rfl)
      rw [List.length_append] at e
      have k : i+1 < 2^m := counter (by omega)
      rw [dir_size] at e ⊢
      rw [List.drop_succ_cons]
      simp only [List.length_cons] at index
      have a := step r k (ih F (by omega) (by rw [List.length_append]; omega))
      exact Run.bound a (by omega)

def lookup : Process (ℕ × ℕ) ℕ :=
  (omitItem.iterate.seq item).port Prod.snd

/-- Read one actual named string. The first component of the
input is its index, the second the serialized block and suffix. -/
theorem lookup_run (F : Params) (tail : Bits) (i : ℕ) (s : Bits) (index : F[i]? = some s)
    (e : (directory F ++ tail).length ≤ m) :
    lookup.Run m p (i,asNat (directory F ++ tail)) (24*(directory F).length)
      (asNat s) false := by
  have i₀ : i < F.length := (List.getElem?_eq_some_iff.mp index).choose
  have v := (rewind (p := p) F tail i i₀.le e).result
  have k : F.drop i = s::F.drop (i+1) := by
    rw [List.drop_eq_getElem_cons i₀,(List.getElem?_eq_some_iff.mp index).choose_spec]
  rw [k] at v
  have d (F : Params) (i : ℕ) : (directory (F.drop i)).length ≤ (directory F).length := by
    induction i generalizing F with
    | zero => simp
    | succ i ih =>
      cases F with
      | nil => simp
      | cons x F => rw [List.drop_succ_cons,dir_size]; have := ih F; omega
  have l := d F i
  rw [k] at l
  rw [List.length_append] at e
  have u := v.seq (read_item s (F.drop (i+1)) tail (by rw [List.length_append]; omega))
  rw [dir_size] at l
  exact (u.port (C := ℕ) Prod.snd (z := asNat s) (fun _ => rfl)).bound (by omega)

end
end Gacs.Paper.Uniform.Process
