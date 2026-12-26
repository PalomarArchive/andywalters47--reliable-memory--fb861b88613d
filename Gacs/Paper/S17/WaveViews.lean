module

public import Gacs.Paper.S17.WaveLink

/-! 17.2 → paid healthy crossing. Apply the physical test of Algorithm 13.3 at all addresses on the line, including the two actual endcells of each colony. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Turn

open MeasureTheory Eleven Twelve Thirteen Fourteen Control
open Ten (Input)
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {x : ℤ} {i : Input (Control.S s)} {m k d t : ℕ} {j : Bool}

def seat (s : Level) (x : ℤ) := x % (s.Q:ℤ)

def triple (r : ℤ → Control.S s) (x : ℤ) : Input (Control.S s) :=
  ⟨r x,fun j => r (x+sign j),fun _ => true⟩

def full (r : ℤ → Control.S s) (t : ℕ) := ∀ x, Good (seat s x) t (r x).2

variable {r : ℤ → Control.S s}

/-- Repeated physical colonies have exactly these member addresses. -/
theorem inside (s : Level) (x : ℤ) :
    0 ≤ seat s x ∧ seat s x < (s.Q:ℤ) := by
  have p := (stages s).1
  exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩

/-- Moves on the same colony have their ordinary signed displacement. -/
theorem interior {j : Bool} (h : 0 ≤ seat s x+sign j)
    (l : seat s x + sign j < (s.Q:ℤ)) :
    seat s (x+sign j) = seat s x + sign j := by
  unfold seat at *
  rw [← Int.emod_add_emod,Int.emod_eq_of_lt h l]

/-- Every interior pair is linked and the only exceptions
are the legitimately protected outer addresses. -/
theorem ordered (ok : full r t) (x : ℤ) : Quiet (triple r x) := by
  refine ⟨(ok x).here,(ok x).cold,fun j => (ok _).here,fun j => (ok _).cold,fun j => (ok _).live,?_,
    fun j => owed_firm (ok x).phase ((ok x).deep j)⟩
  intro j
  have place : (cells (triple r x)).center.addr.val = seat s x := (ok x).site
  have w := inside s x
  by_cases e : 0 ≤ seat s x+sign j ∧ seat s x+sign j < (s.Q:ℤ)
  · exact .inl ⟨rfl,adjacent_old (ok x) (ok _) (interior e.1 e.2)⟩
  right
  rw [endCell,index,place,Int.emod_eq_of_lt w.1 w.2]
  cases j <;> simp [endAddr,sign] at e ⊢ <;> omega

/-- The address of the physical neighbor at any paired
port must be the correct signed displacement, even at a cut. -/
theorem within (ok : full r t)
    (h : siblings (cells (triple r x)).center ((cells (triple r x)).side j) j) :
    seat s (x+sign j) = seat s x + sign j := by
  have l : (cells (triple r x)).center.addr.val = seat s x := (ok x).site
  have m : ((cells (triple r x)).side j).addr.val = seat s (x+sign j) := (ok _).site
  rw [←l,←m]
  rcases h.2.2.1 with e|e
  · exact e.2.1
  have left := inside s x
  have right := inside s (x+sign j)
  have q := e.1
  rw [index,index,l,m,Int.emod_eq_of_lt left.1 left.2,Int.emod_eq_of_lt right.1 right.2] at q
  rwa [l,m]

/-- Every noncentral member has a real closer neighbor.
This includes the endcells, without a fictitious port. -/
theorem nearer (p : 0 < dist s (seat s x)) :
    ∃ j, seat s (x+sign j) = seat s x+sign j ∧
      dist s (seat s x) = dist s (seat s (x+sign j)) + 1 := by
  have h := inside s x
  have q := (stages s).1
  unfold dist center at p
  rcases lt_or_ge (seat s x) ((s.Q:ℤ)/2) with a|a
  · have e := interior (s:=s) (x:=x) (j:=true) (by simp [sign]; omega) (by simp [sign]; omega)
    refine ⟨true,e,?_⟩
    unfold dist center
    rw [e,show sign true = 1 by rfl]
    omega
  have e := interior (s:=s) (x:=x) (j:=false) (by simp [sign]; omega) (by simp [sign]; omega)
  refine ⟨false,e,?_⟩
  unfold dist center
  rw [e,show sign false = -1 by rfl]
  omega

/-- The actual low-half guard on the complete triple has
the phase used in the synchronous clock formula. -/
theorem eligible (ok : full r t) (x : ℤ)
    (before : (r x).2.core.val.age.val < s.U-1)
    (h : owed (dist s (seat s x)) t ≤ 65) :
    mayMarch (cells (triple r x)) ↔ ready (dist s (seat s x)) t := by
  constructor
  · intro g
    by_contra z
    have p : 0 < dist s (seat s x) :=
      Nat.pos_of_ne_zero (mt (hot h).2.2 z)
    obtain ⟨j,loc,e⟩ := nearer p
    exact cannot_go (j:=j) (ok x) (ok _) e before h z
      ((g.2.2 j rfl (adjacent_old (ok x) (ok _) loc)).resolve_right
        (fun permit => permit.2.2.1 (ok (x+sign j)).here))
  intro good
  exact ⟨(ok x).cold,before,fun _ _ link =>
    Or.inl (can_go (ok x) (ok _) (within ok link) before h good)⟩

end
end Gacs.Paper.Seventeen.Turn
