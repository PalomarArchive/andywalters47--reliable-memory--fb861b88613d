module

public import Gacs.Paper.Uniform.LetList

/-! I → §9.6. Parse each operation and its actual argument
stream. Literals and Param follow the two tagged alternatives.
The returned register contains the answer before clipping it
to the target field. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Reader
open Nine Process
open Strong (Triple)
noncomputable section
variable {m q : ℕ} {p : Bits} {P : Rules} {F : Params} {r : Triple q}

theorem Room.wide (h : Room m F r) : 2*q+1 ≤ m := by
  have u := h.data
  rw [sourceWords,List.length_append,inputsOf,List.length_append,List.length_append,
    List.length_ofFn,List.length_ofFn,List.length_ofFn] at u
  have := dir_bound F
  omega

def arith := usingValue (sequence getNumber arguments) standard
def direct : Reader ℕ := map (sequence getNumber arguments) Prod.fst
def paramInputs : Reader Call :=
  map (paired (sequence (sequence getNumber getNumber) arguments))
    (fun z => (z.1.1,z.1.2,z.2))
def viaName := usingValue paramInputs access

def viaLets : Reader ℕ := map (sequence expression arguments) Prod.fst
def calcValue := option (option (option viaLets viaName) direct) arith

def body : Operation → List Nine.Atom
  | .lets ts => ts
  | _ => []

def reserve (op : Operation) := Expr.weight (body op)

def calcCost (m : ℕ) (xs : List Source) (op : Operation) :=
  argCost m xs + 80*m + 80 + (body op).length*(action m+5)

def namedOp (valid : Source → Prop) (F : Params) : Operation → Prop
  | .param i _ => i ≤ F.length
  | .lets ts => ∃ a : Expr, ts = a.code ∧ a.height ≤ cells ∧ a.uses valid F
  | _ => True

def raw (P : Rules) (F : Params) (x : TripleReg) (r : Triple q) (op : Operation) :=
  match builtin op with
  | .inl i => numerical x.1 x.2.1 x.2.2 i
  | .inr (.inl d) => d
  | .inr (.inr (.inr t)) => localValue F r t
  | .inr (.inr (.inl (i,a))) => (bitAt (parameter P F i) (x.1-a)).toNat

theorem arith_run (i : ℕ) (xs : List Source) (hi : i ≤ 6) (h : Room m F r)
    (e : ∀ s ∈ xs, fitsSlice m F r s.field) :
    let a := values (sources xs F r)
    Reads arith m p (context P F r) (number.write i ++ (many fieldArg).write xs)
      (argCost m xs + 44*m + 70) (numerical a.1 a.2.1 a.2.2 i) := by
  intro a t l
  have z : i < 2^m := literal_fit i (by rw [List.length_append,List.length_append] at l; omega)
  have d := builtin_run (p := p) i _ _ a.2.2 hi z
    (value_lt xs F r 0) (value_lt xs F r 1) h.wide
  have u := ((literal i p (context P F r)).seq (arguments_run xs h e)).use d
  exact (u t l).bound (by omega)

theorem direct_run (d : ℕ) (xs : List Source) (h : Room m F r)
    (e : ∀ s ∈ xs, fitsSlice m F r s.field) :
    Reads direct m p (context P F r) (number.write d ++ (many fieldArg).write xs)
      (argCost m xs + 20*m + 10) d := by
  have a := (literal d p (context P F r)).seq (arguments_run xs h e)
  exact (a.map (B := ℕ) Prod.fst (y := d) (fun _ => rfl)).bound (by omega)

theorem via_run (i a : ℕ) (xs : List Source) (hi : i ≤ F.length) (h : Room m F r)
    (e : ∀ s ∈ xs, fitsSlice m F r s.field) (l : (rules.write P).length ≤ m) :
    Reads viaName m p (context P F r) ((pair number number).write (i,a) ++ (many fieldArg).write xs)
      (argCost m xs + 78*m + 44) (bitAt (parameter P F i)
        ((values (sources xs F r)).1-a)).toNat := by
  let x := values (sources xs F r)
  have v := (((literal i p (context P F r)).seq (literal a _ _)).seq
    (arguments_run xs h e)).paired
  have u := v.map (B := Call) (fun z => (z.1.1,z.1.2,z.2))
    (y := ((i,a),x,context P F r)) (fun _ => rfl)
  intro t b
  have ha : a < 2^m := literal_fit a (by
    change ((number.write i ++ number.write a) ++ _ ++ _).length ≤ m at b
    simp only [List.length_append] at b; omega)
  have hx : x.1 < 2^m := (value_lt xs F r 0).trans_le (Nat.pow_le_pow_right (by decide) h.word)
  exact ((u.use (access_run i a x hi h l hx ha)) t b).bound (by omega)

/-- Every defined operation is supported, including division by
zero. A positive parameter index must name an actual entry. -/
theorem calculate_run (op : Operation) (xs : List Source) (hi : namedOp (fun s => fitsSlice m F r s.field) F op)
    (room : 2*(reserve op * budget F q)+1 ≤ m)
    (h : Room m F r) (e : ∀ s ∈ xs, fitsSlice m F r s.field) (l : (rules.write P).length ≤ m) :
    Reads calcValue m p (context P F r) (operation.write op ++ (many fieldArg).write xs)
      (calcCost m xs op) (raw P F (values (sources xs F r)) r op) := by
  have k (i : ℕ) (g : i ≤ 6) := (arith_run (P := P) (p := p) i xs g h e).left
    (option (option viaLets viaName) direct)
  unfold calcCost
  cases op with
  | copy => exact (k 0 (by decide)).bound (by omega)
  | plus => exact (k 1 (by decide)).bound (by omega)
  | minus => exact (k 2 (by decide)).bound (by omega)
  | times => exact (k 3 (by decide)).bound (by omega)
  | quotient => exact (k 4 (by decide)).bound (by omega)
  | remainder => exact (k 5 (by decide)).bound (by omega)
  | majority => exact (k 6 (by decide)).bound (by omega)
  | literal d => exact (((direct_run d xs h e).left _).right _).bound (by omega)
  | param i a => exact ((((via_run i a xs hi h e l).left _).right _).right _).bound (by omega)
  | lets ts =>
    obtain ⟨v,rfl,b,f⟩ := hi
    have a := (expression_run (P := P) (p := p) h v f room b).seq (arguments_run xs h e)
    have u := a.map (B := ℕ) Prod.fst (y := localValue F r v.code) (fun _ => rfl)
    exact (((u.right _).right _).right _).bound (by rw [body]; omega)

end
end Gacs.Paper.Uniform.Reader
