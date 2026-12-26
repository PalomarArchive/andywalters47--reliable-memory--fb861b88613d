module

public import Gacs.Paper.Uniform.Parameters

/-! I → §9.2. The only prefix before literal My-rules is its
self-delimiting length. The first named parameter is the binary
width of one raw argument. Both are read by the same fixed
graph. These positions do not encode operations or answers. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Process
open Nine
open Strong (Triple Word)
noncomputable section

abbrev Old := ℕ × ℕ × ℕ
abbrev Context := ℕ × ℕ × Old

def unpack := drop.zip take

variable {m q : ℕ} {p : Bits}

theorem unpack_run (a t : Bits) (e : (a ++ t).length ≤ m) :
    unpack.Run m p (a.length,asNat (a ++ t)) (24*a.length+13) (asNat t,asNat a) false :=
  ((after a t e).zip (before a t (by rw [List.length_append] at e; omega))).bound (by omega)

def args : Process (ℕ × ℕ) Old :=
  (unpack.save.seq
    (unpack.retain ℕ |>.fromPort (fun u => ((u.2.1,u.1.1),u.1.2))))
    |>.port (fun u => (u.2,u.1.2,u.1.1))

def old (r : Triple q) : Old :=
  (asNat (List.ofFn r.1),asNat (List.ofFn r.2.1),asNat (List.ofFn r.2.2))

theorem args_run (r : Triple q) (e : (inputsOf r).length ≤ m) :
    args.Run m p (q,asNat (inputsOf r)) (48*q+27) (old r) false := by
  let a := List.ofFn r.1
  let b := List.ofFn r.2.1
  let c := List.ofFn r.2.2
  have x := (unpack_run (p := p) a (b ++ c) e).save
  have h : (b ++ c).length ≤ m := by
    change (a ++ (b ++ c)).length ≤ m at e
    rw [List.length_append] at e; omega
  have y := (unpack_run (p := p) b c h).retain (asNat a)
  have a₁ : a.length = q := List.length_ofFn
  have b₁ : b.length = q := List.length_ofFn
  rw [a₁] at x; rw [b₁] at y
  unfold args
  apply Run.bound _ (show 24*q+13+1+(24*q+13) ≤ 48*q+27 by omega)
  exact (x.seq (y.fromPort _ (fun _ => rfl))).port _ (fun _ => rfl)

def obtainArgs : Process ℕ Old :=
  ((item.port (C := ℕ) Prod.snd).zip consume.loop).seq args

def sourceWords (F : Params) (r : Triple q) := directory F ++ inputsOf r

theorem obtain_run (H : Params) (r : Triple q)
    (e : (sourceWords (digits q :: H) r).length ≤ m) :
    obtainArgs.Run m p (asNat (sourceWords (digits q :: H) r))
      (24*(directory (digits q :: H)).length+48*q+30) (old r) false := by
  let F := digits q :: H
  have i := read_item (p := p) (digits q) H (inputsOf r) e
  rw [digits_value] at i
  have a := i.port (C := ℕ) Prod.snd (z := q) (fun _ => rfl)
  have b := directory_end (p := p) F (inputsOf r) e
  have l := e
  unfold sourceWords at l
  rw [List.length_append] at l
  have c := (a.zip b).seq (args_run r (by omega))
  apply c.bound
  unfold F
  rw [dir_size]
  omega

def startText (P : Rules) := number.write (rules.write P).length
def load : Process Unit Context :=
  let sizes : Process Unit (ℕ × ℕ) := (input.seq readString).port (fun u => (u.2,u.1))
  let cut := sizes.seq unpack
  let arrange : Process Unit (Old × ℕ × ℕ) :=
    cut.seq ((obtainArgs.retain (ℕ × ℕ)).fromPort (fun u => (u.1,u)))
  arrange.port (fun u => (u.2.2,u.2.1,u.1))

def context (P : Rules) (F : Params) (r : Triple q) : Context :=
  (asNat (rules.write P),asNat (sourceWords F r),old r)

def initial (P : Rules) (F : Params) (r : Triple q) :=
  startText P ++ formInput P F r

/-- One common startup procedure decodes the tape into Work
registers. My-rules, the original named block and all three
operands are retained. -/
theorem load_run (P : Rules) (H : Params) (r : Triple q)
    (e : (initial P (digits q :: H) r).length ≤ m) :
    load.Run m (initial P (digits q :: H) r) () (48*m+60)
      (context P (digits q :: H) r) false := by
  let F := digits q :: H
  let a := rules.write P
  let d := sourceWords F r
  let z := initial P F r
  have raw : formInput P F r = a ++ d := List.append_assoc .. 
  have l : (a ++ d).length ≤ m := by
    rw [← raw]
    unfold initial at e
    rw [List.length_append] at e; exact Nat.le_of_add_left_le e
  have u : d.length ≤ m := Nat.le_of_add_left_le (List.length_append ▸ l)
  have n := (input_run (m := m) z).seq (read_number a.length (formInput P F r) e)
  rw [raw] at n
  have w := n.port (C := ℕ × ℕ) (fun g => (g.2,g.1))
    (z := (a.length,asNat (a ++ d))) (fun _ => rfl)
  have cut := w.seq (unpack_run a d l)
  have f := (obtain_run (p := z) H r u).retain (asNat d,asNat a)
  have app := cut.seq (f.fromPort (A := ℕ × ℕ) (fun b : Bool × Bool => (b.1,b))
    (x := (asNat d,asNat a)) (fun _ => rfl))
  have ready := app.port (C := Context) (fun u => (u.2.2,u.2.1,u.1))
    (z := context P F r) (fun _ => rfl)
  apply ready.bound
  unfold initial startText at e
  change (number.write a.length ++ formInput P F r).length ≤ m at e
  rw [raw,List.length_append,number_size,List.length_append] at e
  unfold d sourceWords at e
  rw [List.length_append] at e
  have n₀ : (inputsOf r).length = 3*q := by
    simp only [inputsOf,List.length_append,List.length_ofFn]; omega
  rw [n₀] at e
  unfold F at e
  omega

end
end Gacs.Paper.Uniform.Process
