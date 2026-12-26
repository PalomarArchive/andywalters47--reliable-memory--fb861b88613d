module

public import Gacs.Paper.S09.Computation

/-! The use of Theorem 8.1 in Definition 9.3. Encode Cur and Prev
as consecutive blocks of standard symbols, then Age as one
standard symbol. Board #4031 records the need to keep delimiter
cells fixed and the all-star configuration quiet. -/

@[expose] public section

namespace Gacs.Paper.Nine

open scoped Classical
noncomputable section

open Eight

variable {k : ℕ}

def bigger (k : ℕ) := k+2+k+1
abbrev Full (k : ℕ) := Tape (bigger k)

def ageLetter (d : ZMod 3) : Letter :=
  if d = 0 then .zero else if d = 1 then .one else .delimiter

def ageNumber : Letter → ZMod 3
  | .zero => 0
  | .one => 1
  | .delimiter => 2
  | .star => 0

/-- Each of the three permitted ages has a unique non-star
letter. The spare symbol marks an inactive record. -/
theorem age_code : ∀ d, ageNumber (ageLetter d) = d ∧ ageLetter d ≠ .star := by decide

def combined (s : Cell (Tape k) 3) : Full k :=
  Fin.snoc (α := fun _ => Letter) (Fin.append (m := k+2) (n := k+2) (Cur s) (Prev s)) (ageLetter (Age s))

def current (u : Full k) : Tape k := fun i => u (i.castAdd (k+2)).castSucc
def previous (u : Full k) : Tape k := fun i => u (i.natAdd (k+2)).castSucc
def digit (u : Full k) := u (Fin.last (k+2+(k+2)))
def fields (u : Full k) : Cell (Tape k) 3 := (current u, previous u, ageNumber (digit u))

/-- The Cur track is the whole original computing state. -/
theorem combined_cur (s : Cell (Tape k) 3) : current (combined s) = Cur s := by
  funext i
  change Fin.snoc (α := fun _ => Letter) (Fin.append (m := k+2) (n := k+2) (Cur s) (Prev s)) (ageLetter (Age s))
    (i.castAdd (k+2)).castSucc = _
  rw [Fin.snoc_castSucc,Fin.append_left]

/-- The second block carries the immediately preceding Cur. -/
theorem combined_prev (s : Cell (Tape k) 3) : previous (combined s) = Prev s := by
  funext i
  change Fin.snoc (α := fun _ => Letter) (Fin.append (m := k+2) (n := k+2) (Cur s) (Prev s)) (ageLetter (Age s))
    (i.natAdd (k+2)).castSucc = _
  rw [Fin.snoc_castSucc,Fin.append_right]

/-- The last symbol is the clock. -/
theorem combined_digit (s : Cell (Tape k) 3) : digit (combined s) = ageLetter (Age s) :=
  Fin.snoc_last (n := k+2+(k+2)) (α := fun _ => Letter) (ageLetter (Age s))
    (Fin.append (m := k+2) (n := k+2) (Cur s) (Prev s))

/-- Packing then unpacking recovers all three soldier fields. -/
theorem combined_fields (s : Cell (Tape k) 3) : fields (combined s) = s := by
  rw [fields,combined_cur,combined_prev,combined_digit,(age_code _).1]
  rfl

/-- The two named tracks have the same physical coordinates
as before adding the auxiliary fields. -/
theorem io_coordinates (u : Full k) : current u 0 = u 0 ∧ current u 1 = u 1 := by
  constructor
  · apply congrArg u
    apply Fin.ext
    simp
  · apply congrArg u
    apply Fin.ext
    simp

/-- The initialization of 9.1 gives the correct current record
and zero age for every interior input including a padding star. -/
theorem interior (k : ℕ) (a : Letter) :
    current (initialized (bigger k) a) = initialized k a ∧
    digit (initialized (bigger k) a) = .zero := by
  constructor
  · funext i
    simp [current,initialized]
  · simp [digit,initialized]
    omega

/-- The direct rule of Theorem 8.1, without the guard of
Definition 3.5, would update even a uniform row of walls. -/
theorem wall_conflict (M : Computer) :
    let u : Cell (Tape M.work) 3 := (wall _,fun _ => .zero,0)
    march M.Tr 3 (u,u,u) ≠ u := by
  intro u
  have e : allowed u u u := by simp [allowed,ahead,amod_zero]
  rw [march,ite_eq_left e]
  exact advance_changes _ (by decide) _ _ _

end
end Gacs.Paper.Nine
