module

public import Gacs.Paper.S03.Alphabet
public import Gacs.Paper.S08.Theorem81

/-! Definition 9.1, scalar input and output tracks in the
standard alphabet. Interior sites run from 1 to s−1 inclusive.
The exterior is fixed to the wall state for definiteness. -/

@[expose] public section

namespace Gacs.Paper.Nine

open scoped Classical
noncomputable section

abbrev Tape (k : ℕ) := StringOf (k+2)

def Input {k : ℕ} (s : Tape k) : StringOf 1 := fun _ => s 0
def Output {k : ℕ} (s : Tape k) : StringOf 1 := fun _ => s 1

structure Computer where
  work : ℕ
  Tr : Transition (Tape work)
  standard : Standard Tr Input Output

abbrev Text := List Letter

def wall (k : ℕ) : Tape k := fun _ => .delimiter
def initialized (k : ℕ) (a : Letter) : Tape k := fun i =>
  if i.val = 0 then a else if i.val = 1 then .star else .zero

def setup (k : ℕ) (X : Text) (s : ℕ) (x : ℤ) : Tape k :=
  if 0 < x ∧ x < s then initialized k (X[(x-1).toNat]?.getD .star) else wall k

variable (M : Computer) (X : Text) (s : ℕ)

def output (t : ℕ) (x : ℤ) := evolve M.Tr (setup M.work X s) t x 1

def result (t : ℕ) (Y : Text) :=
  X.length ≤ s-1 ∧ Y.length = s-1 ∧
    ∀ n : ℕ, n+1 < s → output M X s t (n+1) ≠ .star ∧
      Y[n]? = some (output M X s t (n+1))

/-- The two fixed endpoints of the computation carry only
delimiters at initialization. -/
theorem endpoints (k : ℕ) : setup k X s 0 = wall k ∧ setup k X s s = wall k := by
  simp [setup]

/-- In a standard medium a wall cell is unchanged, whatever
its two neighbors do. -/
theorem wall_fixed (a : Config ℤ (Tape M.work)) (x : ℤ)
    (e : a x = wall M.work) (t : ℕ) : evolve M.Tr a t x = wall M.work := by
  induction t with
  | zero => exact e
  | succ t ih =>
    rw [evolve,nextRow,triple,ih]
    exact M.standard.delimiter _ _ _ (fun _ => rfl)

/-- The walls in Figure 7 isolate the entire computation from
all exterior cells for every number of steps. -/
theorem isolated (a : Config ℤ (Tape M.work))
    (same : ∀ x : ℤ, 0 ≤ x → x ≤ s → a x = setup M.work X s x) (t : ℕ) :
    ∀ x : ℤ, 0 ≤ x → x ≤ s → evolve M.Tr a t x = evolve M.Tr (setup M.work X s) t x := by
  induction t with
  | zero => exact same
  | succ t ih =>
    intro x l r
    by_cases b : x = 0 ∨ x = s
    · have e : setup M.work X s x = wall M.work := by
        rcases b with rfl | rfl
        · exact (endpoints X s _).1
        · exact (endpoints X s _).2
      rw [wall_fixed M a x ((same x l r).trans e),wall_fixed M _ x e]
    · rw [evolve,evolve,nextRow,nextRow,triple,triple,ih _ (by omega) (by omega),
        ih _ l r,ih _ (by omega) (by omega)]

/-- At a fixed location, an already written output is permanent. -/
theorem unchanged (x : ℤ) {t u : ℕ} (le : t ≤ u) (done : output M X s t x ≠ .star) :
    output M X s u x = output M X s t x := by
  induction u,le using Nat.le_induction with
  | base => rfl
  | succ u _ ih =>
    have m := (monotone_iff M.Tr Output).mp M.standard.monotone
    have a : output M X s u x ≠ .star := ih ▸ done
    let f := evolve M.Tr (setup M.work X s) u
    exact (m (f (x-1)) (f x) (f (x+1)) 0 a).trans ih

/-- Definition 9.1's output word cannot change after a
completed computation. -/
theorem stable {t u : ℕ} {Y : Text} (r : result M X s t Y) (le : t ≤ u) :
    result M X s u Y := by
  refine ⟨r.1,r.2.1,fun n l => ?_⟩
  rw [unchanged M X s _ le (r.2.2 n l).1]
  exact r.2.2 n l

/-- The state at date t cannot distinguish initial rows
which agree within t sites on either side. -/
theorem cone {S : Type} (T : Transition S) (a b : Config ℤ S)
    (t : ℕ) (x : ℤ) (eq : ∀ y, x-t ≤ y → y ≤ x+t → a y = b y) :
    evolve T a t x = evolve T b t x := by
  induction t generalizing x with
  | zero => exact eq _ (by omega) (by omega)
  | succ t ih =>
    rw [evolve,evolve,nextRow,nextRow,triple,triple]
    rw [ih (x-1) (by intro y l r; apply eq <;> omega),ih x (by intro y l r; apply eq <;> omega),
      ih (x+1) (by intro y l r; apply eq <;> omega)]

end
end Gacs.Paper.Nine
