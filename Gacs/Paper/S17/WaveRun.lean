module

public import Gacs.Paper.S17.WaveLast

/-! 17.2 → decision on the cut. Exhibit an actual synchronized Control.step history with full member domains, all delayed timers in use and no older damage influencing the crossing. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Turn

open MeasureTheory Eleven Twelve Thirteen Fourteen Control
open Ten (Input)
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {x : ℤ} {i : Input (Control.S s)} {m k d t : ℕ} {j : Bool}

/-- A valid, full, nondoomed seed at the selected late age.
The delayed counters are loaded, including March and both Die
phases. Every other field starts from the ordinary blank record. -/
def stock (s : Level) (x : ℤ) : Control.S s :=
  let g := inside s x
  let addr : Address s := ⟨seat s x,by rw [Set.mem_Ico]; omega⟩
  let u : Age s := ⟨origin s,by have := Fifteen.long_age s; unfold origin; omega⟩
  let c : Cell s := {(blankData s).core.val with
    kind := .member, addr := addr, age := u}
  (false,{blankData s with core := ⟨c,g⟩})

/-- Direct synchronous calls of the same finite table at
all sites. No fields are forced after the starting date,
apart from the unrestricted incoming random bits. -/
def evolve (z : ℤ → Control.S s) (coins : ℕ → ℤ → Bool) : ℕ → ℤ → Control.S s
  | 0 => z
  | t+1 => fun x => (coins t x, Control.step s (triple (evolve z coins t) x))

variable {z : ℤ → Control.S s} (coins : ℕ → ℤ → Bool)

/-- The initial state is realizable for every width in the
actual hierarchy. There is no hypothesis about old timers. -/
theorem loaded_start (s : Level) : full (stock s) 0 := by
  intro x
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,fun _ => Control.holds_one le_rfl,rfl⟩
  change origin s = since s (dist s (seat s x)) 0
  simp [since,laps]

/-- Every site short of its first paid cut has the prescribed
March phase. This includes blocked endcells and blocked last-age
members waiting for the first central crossing. -/
theorem held_profile (ok : full z t) (pre : t < turn)
    (x : ℤ) (later : t+1 < turn ∨ 0 < dist s (seat s x)) :
    Good (seat s x) (t+1) (Control.step s (triple z x)) := by
  have old := ok x
  have after : s.process < (z x).2.core.val.age.val := by
    rw [old.age]
    have start := (warm (s:=s) (d:=0) (t:=0)
      (by have := (stages s).1; omega) (by decide)).1
    unfold since at *
    exact start.trans_le (Nat.add_le_add_left (Nat.zero_le _) _)
  have l := (z x).2.core.val.age.isLt
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt l) with before|last
  · exact write (ordered ok x) old (fun j => (ok _).deep j) (fun j => (ok _).awake) after before (eligible ok x before)
  refine lasts (ordered ok x) old (fun j => (ok _).deep j) (fun j => (ok _).awake) after last ?_ (released ok pre last)
  intro due
  have := charged_last ok pre last due
  omega

/-- From the specified starting row through the true
last-age deadline every control call is paid. This follows
on the entire line, including both outer endpoints. -/
theorem trajectory (seed : full z 0) (e : t < turn) :
    full (evolve z coins t) t := by
  induction t with
  | zero => exact seed
  | succ t ih =>
    intro x
    exact held_profile (ih (by omega)) (by omega) x (.inl e)

/-- The actual ordinary member at each address of one
physical colony, with no modular relabeling after a reset. -/
def visible (z : ℤ → Control.S s) (k : ℕ) := (z (k:ℤ)).2.core.val

/-- Within this colony the residue agrees with the address. -/
theorem on_base (q : k < s.Q) : seat s (k:ℤ) = (k:ℤ) :=
  Int.emod_eq_of_lt (by omega) (by omega)

/-- Every pre-crossing row admits the printed full domain
and every covered cell is an actual nondoomed member. -/
theorem intact (seed : full z 0) (e : t < turn) :
    Thirteen.full (visible (evolve z coins t)) ∧
    (∀ k < s.Q, (visible (evolve z coins t) k).kind = .member ∧
      (visible (evolve z coins t) k).doomed = false) := by
  have ok := trajectory coins seed e
  refine ⟨⟨⟨?_,?_⟩,?_⟩,fun i _ => ⟨(ok _).here,(ok _).live⟩⟩
  · intro k _
    have m : (visible (evolve z coins t) k).kind = .member := (ok _).here
    rw [m]
    trivial
  · intro k p
    exact adjacent_old (ok k) (ok (k+1:ℕ))
      (by rw [on_base p,on_base (Nat.lt_of_succ_lt p)]; simp [sign])
  intro k p
  have e : (visible (evolve z coins t) k).addr.val = seat s (k:ℤ) := (ok _).site
  rw [index,e,on_base p]
  exact on_base p

end
end Gacs.Paper.Seventeen.Turn
