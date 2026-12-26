module

public import Gacs.Paper.S09.Commutative

/-! Definition 9.3. On the exactly initialized strip of Definition
9.1 the standard commutative version of §8 has the same output
as the given computation at every synchronous date. -/

@[expose] public section

namespace Gacs.Paper.Nine

open scoped Classical
noncomputable section

open Eight
variable {k : ℕ}

def sameDate (t : ℕ) (s : Full k) :=
  current s 0 ≠ .delimiter → working s ∧ Age (fields s) = (t : ZMod 3)

/-- All interior cells start with zero age and the same original
state. Both walls have delimiter input. -/
theorem setup_fields (k : ℕ) (X : Text) (s : ℕ) (x : ℤ) :
    current (setup (bigger k) X s x) = setup k X s x ∧
    sameDate 0 (setup (bigger k) X s x) := by
  simp only [setup]
  split
  · refine ⟨(interior _ _).1,fun h => ⟨⟨h,?_⟩,?_⟩⟩
    · rw [(interior _ _).2]
      decide
    · simp only [Age,fields,(interior _ _).2,Nat.cast_zero,ageNumber]
  · exact ⟨rfl,fun h => False.elim (h rfl)⟩

/-- On a synchronous date a working cell can advance and
sees the current symbol of each neighbor, including a wall. -/
theorem current_seen {t : ℕ} {s n : Full k} (h : Age (fields s) = (t : ZMod 3))
    (g : sameDate t n) : waitsFor s n ∧ sees s n = current n := by
  by_cases a : working n
  · have e := (g a.1).2.trans h.symm
    constructor
    · intro _
      rw [ahead,e,sub_self,amod_zero]
    · rw [sees,ite_eq_left a,view,ite_eq_left e]
      rfl
  · exact ⟨fun e => False.elim (a e),ite_eq_right a⟩

variable (M : Computer) (X : Text) (s : ℕ)

/-- The transition preserves the date invariant and performs
the same computation at each site. -/
theorem synchronous_action {t : ℕ} {l c r : Full M.work}
    (a : sameDate t l) (b : sameDate t c) (d : sameDate t r) :
    current (marching M (l,c,r)) = M.Tr (current l,current c,current r) ∧
    sameDate (t+1) (marching M (l,c,r)) := by
  by_cases fixed : current c 0 = .delimiter
  · have e : marching M (l,c,r) = c := ite_eq_right fun h => h.1.1 fixed
    rw [e,M.standard.delimiter (current l) (current c) (current r) (fun _ => fixed)]
    exact ⟨rfl,fun h => False.elim (h fixed)⟩
  obtain ⟨w,h⟩ := b fixed
  obtain ⟨p,u⟩ := current_seen h a
  obtain ⟨q,v⟩ := current_seen h d
  have e : marching M (l,c,r) = combined (action M l c r) :=
    ite_eq_left (show may l c r from ⟨w,p,q⟩)
  rw [e,combined_cur]
  constructor
  · simp only [Cur,action,u,v]
  · intro _
    refine ⟨still_working M w,?_⟩
    rw [combined_fields]
    change Age (fields c) + 1 = _
    rw [h,Nat.cast_succ]

/-- At every date and every site, projection to Cur is exactly
the original computation from 9.1 on the same word and space. -/
theorem computer_run (t : ℕ) (x : ℤ) :
    current (evolve (marching M) (setup (bigger M.work) X s) t x) =
      evolve M.Tr (setup M.work X s) t x ∧
    sameDate t (evolve (marching M) (setup (bigger M.work) X s) t x) := by
  induction t generalizing x with
  | zero => exact setup_fields _ _ _ _
  | succ t ih =>
    have e := synchronous_action M (ih (x-1)).2 (ih x).2 (ih (x+1)).2
    rw [(ih (x-1)).1,(ih x).1,(ih (x+1)).1] at e
    exact e

/-- No extra synchronous time or space is needed to make the
given standard computer commutative. This covers readings at
particular output positions as well as full output strings. -/
theorem computer_output (t : ℕ) (x : ℤ) :
    output (computer M) X s t x = output M X s t x := by
  have e := congrFun (computer_run M X s t x).1 1
  rw [(io_coordinates _).2] at e
  exact e

/-- The definition of computation result is invariant under
the standard version of Theorem 8.1. -/
theorem computer_result (t : ℕ) (Y : Text) :
    result (computer M) X s t Y ↔ result M X s t Y := by
  simp only [result,computer_output]

end
end Gacs.Paper.Nine
