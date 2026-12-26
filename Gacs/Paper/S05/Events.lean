module

public import Gacs.Paper.S05.Amplifier

/-! Gács §5.3, pp. 46–47. Define Eₖ and its finite
intersections along the unique ancestor of a requested
site. Histories at the next level are computed by the
given projection, (5.11) is used on the whole window. -/

@[expose] public section

namespace Gacs.Paper
open Gacs.Strong (Word read)
noncomputable section

variable {cap : ℕ → ℕ} {H : Hierarchy (Letters cap)}
    (A : Amplifier cap) (C : CodeComplex H 2) (ρ : ℤ → Word 2)
    (D : ℕ → Time) {ε δ : ℕ → ℝ}

def correct (k : ℕ) (z : ℤ) (t : Time) (h : History ℤ (Letters cap k)) :=
  ∀ u, nearDate (D k) t u →
    occupied (A.M k).vacancy (h (place H k z) u) ∧
    read (C.F k) (h (place H k z) u) = payload H ρ k z

def through : ∀ (_n k : ℕ) (_ : ℤ) (_ : Time), History ℤ (Letters cap k) → Prop
  | 0,k,z,t,h => correct A C ρ D k z t h
  | n+1,k,z,t,h => correct A C ρ D k z t h ∧
    through n (k+1) (parent H k z) t ((A.Φ k).project h)

def failure {Ω : Type} (n k : ℕ) (z : ℤ) (t : Time) (η : Ω → History ℤ (Letters cap k)) :=
  {ω | ¬through A C ρ D n k z t (η ω)}

def loss {Ω : Type} (k : ℕ) (z : ℤ) (t : Time) (η : Ω → History ℤ (Letters cap k)) :=
  missed (A.M k).vacancy (A.M (k+1)).vacancy (H.φ k)
    (read (C.F k)) (read (C.F (k+1))) (fieldSpec H k) (D k) (D (k+1))
    η ((A.Φ k).project ∘ η) (place H k z) (place H (k+1) (parent H k z)) (address H k z) t

variable {A C ρ D} {k : ℕ} {z : ℤ} {t : Time}

/-- If the radius increases, every date of the smaller
window belongs to the larger one, with the same endpoint
conventions as Definition 4.25. -/
theorem near_mono {a b u : Time} (le : a ≤ b) (h : nearDate a t u) : nearDate b t u :=
  ⟨h.1.trans_le (add_le_add_right le u),h.2.trans (add_le_add_right le t)⟩

/-- Throughout a correct window the distinguished field
is stationary and the cell remains occupied. -/
theorem correct_stationary {h : History ℤ (Letters cap k)} (pos : 0 < D k)
    (ok : correct A C ρ D k z t h) :
    stationary (A.M k).vacancy (read (C.F k)) (D k) h (place H k z) t :=
  fun u hu => ⟨(ok u hu).1,(ok u hu).2.trans (ok t (at_center pos t)).2.symm⟩

/-- Successful trickle-down from a correct parent gives
the correct symbol at the child's field throughout its
smaller window, for fully specified input. -/
theorem correct_child {h : History ℤ (Letters cap k)}
    {g : History ℤ (Letters cap (k+1))}
    (clear : specifiedInput ρ) (le : D k ≤ D (k+1))
    (top : correct A C ρ D (k+1) (parent H k z) t g)
    (st : stationary (A.M k).vacancy (read (C.F k)) (D k) h (place H k z) t)
    (rf : reflects (H.φ k) (read (C.F k)) (fieldSpec H k) (D k)
      h g (place H k z) (place H (k+1) (parent H k z)) (address H k z) t) :
    correct A C ρ D k z t h := by
  intro u hu
  refine ⟨(st u hu).1,specified_forces H clear k z _ ?_⟩
  have eq := payload_child C ρ k (parent H k z) _ (top u (near_mono le hu)).2
    (address H k z)
  rw [coordinate_parent] at eq
  exact eq ▸ rf u hu

/-- Each finite intersection includes its first event. -/
theorem through_first {n : ℕ} {h : History ℤ (Letters cap k)}
    (ok : through A C ρ D n k z t h) : correct A C ρ D k z t h := by
  cases n with
  | zero => exact ok
  | succ _ => exact ok.1

/-- Recursive form of the union on p. 46. If the
intersection fails, either the part above fails or a
trickle-down failure occurs at the current step. -/
theorem failure_step (I : StableInput A C ρ D ε δ)
    (clear : specifiedInput ρ) {Ω : Type} (n k : ℕ) (z : ℤ) (t : Time)
    (η : Ω → History ℤ (Letters cap k)) :
    failure A C ρ D (n+1) k z t η ⊆
      failure A C ρ D n (k+1) (parent H k z) t ((A.Φ k).project ∘ η) ∪
        loss A C D k z t η := by
  intro ω bad
  by_cases top : through A C ρ D n (k+1) (parent H k z) t ((A.Φ k).project (η ω))
  · have good := through_first top
    refine Or.inr ⟨correct_stationary (I.trickle k).2.1 good,fun h => ?_⟩
    exact bad ⟨correct_child clear (I.monotone (Nat.le_succ k)) good h.1 h.2,top⟩
  exact Or.inl top

end
end Gacs.Paper
