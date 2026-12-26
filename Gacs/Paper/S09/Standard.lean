module

public import Gacs.Paper.S09.ComputerFields

/-! Standard computation under the Marching Soldiers scheme, pp.
77–81. A fixed neighbor always presents the same tape. The
transition on moving records is the Cur, Prev and Age rule.
The guards in #4031 implement 3.5(c). -/

@[expose] public section

namespace Gacs.Paper.Nine

open scoped Classical
noncomputable section

open Eight

variable {k : ℕ}

def working (s : Full k) := current s 0 ≠ .delimiter ∧ digit s ≠ .star
def waitsFor (s n : Full k) := working n → ahead (fields s) (fields n)
def sees (s n : Full k) := if working n then view (fields s) (fields n) else current n
def may (l s r : Full k) := working s ∧ waitsFor s l ∧ waitsFor s r

variable (M : Computer)

def action (l s r : Full M.work) : Cell (Tape M.work) 3 :=
  (M.Tr (sees s l,current s,sees s r),current s,Age (fields s)+1)

def marching : Transition (Full M.work) :=
  fun (l,s,r) => if may l s r then combined (action M l s r) else s

/-- Every allowed marching step changes the physical record.
No effective step is lost when the computed value repeats. -/
theorem action_changes (l s r : Full M.work) : combined (action M l s r) ≠ s := by
  intro h
  have e := congrArg fields h
  rw [combined_fields] at e
  exact advance_ne (by decide : 2 < 3) (Age (fields s)) (congrArg Age e)

/-- Moving centers retain their old input symbol. -/
theorem kept_input (l s r : Full M.work) : current (combined (action M l s r)) 0 = current s 0 := by
  rw [combined_cur]
  exact congrFun (M.standard.preserve (sees s l) (current s) (sees s r)) 0

/-- In particular a permitted move does not create an inactive cell. -/
theorem still_working {l s r : Full M.work} (h : working s) :
    working (combined (action M l s r)) := by
  rw [working,kept_input,combined_digit]
  exact ⟨h.1,(age_code _).2⟩

/-- The guarded Marching Soldiers transition is a standard
computing transition on the enlarged tape. Its visible output
is monotone on every trajectory, even from arbitrary records. -/
theorem marching_standard : Standard (marching M) Input Output := by
  constructor
  · intro l s r
    funext j
    change marching M (l,s,r) 0 = s 0
    rw [← (io_coordinates (marching M (l,s,r))).1,← (io_coordinates s).1,marching]
    split
    · exact kept_input M _ _ _
    · rfl
  · apply (monotone_iff _ _).mpr
    intro l s r j h
    change s 1 ≠ .star at h
    change marching M (l,s,r) 1 = s 1
    rw [← (io_coordinates s).2] at h
    rw [← (io_coordinates (marching M (l,s,r))).2,← (io_coordinates s).2,marching]
    split
    · rw [combined_cur]
      exact (monotone_iff M.Tr Output).mp M.standard.monotone
        (sees s l) (current s) (sees s r) j h
    · rfl
  · intro l s r h
    have e : current s 0 = .delimiter := (io_coordinates s).1.trans (h 0)
    exact ite_eq_right fun h => h.1.1 e
  · intro a
    exact ite_eq_right fun h => h.1.2 rfl

def computer : Computer := ⟨bigger M.work,marching M,marching_standard M⟩

/-- Effective updates are exactly the enabled steps of the guarded scheme. -/
theorem may_iff (ξ : Config ℤ (Full M.work)) (x : ℤ) :
    x ∈ free (marching M) ξ ↔ may (ξ (x-1)) (ξ x) (ξ (x+1)) := by
  change (if may (ξ (x-1)) (ξ x) (ξ (x+1)) then
    combined (action M (ξ (x-1)) (ξ x) (ξ (x+1))) else ξ x) ≠ ξ x ↔ _
  split
  · exact iff_of_true (action_changes _ _ _ _) (by assumption)
  · exact iff_of_false (fun h => h rfl) (by assumption)

end
end Gacs.Paper.Nine
