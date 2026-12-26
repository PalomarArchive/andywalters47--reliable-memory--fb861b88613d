module

public import Gacs.Paper.S10.RestorationStack
public import Gacs.Paper.S05.Amplifier
public import Gacs.Paper.S08.Theorem81

/-! §11 pp.107–109. Retain the original payload requirement
even for the storage application. Theorem 7.4 reads Color
(p.217), independently of the particular payload computation.
We check the permitted identity transition for that application.
This does not supply a color rule or a simulation. -/

@[expose] public section

namespace Gacs.Paper.Eleven

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open Ten (Input Rob)
open Strong (Word read)

variable {d : ℕ} {cap : ℕ → ℕ} {H : Hierarchy (Letters cap)}

def complex (spec : ∀ k, Word (trackSize H d k) → Word (trackSize H d k) → Prop)
    (A : Amplifier cap) (C : CodeComplex H d)
    (D : ℕ → Time) (δ : ℕ → ℝ) :=
  ∀ k, trickles (A.M k) (A.M (k+1)) (A.Φ k) (H.φ k)
    (read (C.F k)) (read (C.F (k+1))) (spec k)
    (D k) (D (k+1)) (δ k)

/-- With the standard alphabet readout, the §11 requirement
is exactly the one defined for two-bit symbols in §5. -/
theorem complex_binary (A : Amplifier cap) (C : CodeComplex H 2)
    (D : ℕ → Time) (δ : ℕ → ℝ) :
    complex (fieldSpec H) A C D δ ↔ trickleDown A C D δ := Iff.rfl

/-- Definition 11.2 retains actual simulation in 5.10 and the
trickle-down bound for every single payload child of 5.11,
relative to the declared field specification. -/
theorem complex_components {A : Amplifier cap} {C : CodeComplex H d}
    {spec : ∀ k, Word (trackSize H d k) → Word (trackSize H d k) → Prop}
    {D : ℕ → Time} {δ : ℕ → ℝ} (h : complex spec A C D δ) (n : ℕ) :
    Simulates (A.M n) (A.M (n+1)) (A.Φ n) ∧
    trickles (A.M n) (A.M (n+1)) (A.Φ n) (H.φ n)
      (read (C.F n)) (read (C.F (n+1))) (spec n)
      (D n) (D (n+1)) (δ n) := ⟨A.sim n,h n⟩

variable {S D V : Type}

def carries (M : Rob S D) (germ : S → Prop) (payload : D → V) (T : Transition V) :=
  ∀ u s, Ten.produced M.L M.Tr u s → s ≠ M.L.vacancy.vac →
    germ u.center → (∀ j, u.adjacent j = true) →
    payload (M.L.det s) = T (payload (M.L.det (u.side false)),payload (M.L.det u.center),
      payload (M.L.det (u.side true)))

def keep : Transition V := fun r => r.2.1

/-- 11.3 holds for the identity payload. No effective payload
updates are possible in any configuration. -/
theorem keep_commutative : Eight.commutative (keep (V := V)) :=
  fun _ _ free => False.elim (free rfl)

/-- Every component of the identity payload is monotone and
retains the original value after any number of steps. -/
theorem keep_evolve (ξ : Config ℤ V) (n : ℕ) : evolve keep ξ n = ξ := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

def middle {B : ℕ} (r : Block V B × Block V B × Block V B) (x : ℤ) (h : 0 < B) : V :=
  if p : x < 0 then r.1 ⟨(x+B).toNat,by omega⟩
  else if e : x < B then r.2.1 ⟨x.toNat,by omega⟩
  else r.2.2 ⟨(x-B).toNat % B,Nat.mod_lt _ h⟩

def slowed (T : Transition V) {B : ℕ} (h : 0 < B) (n : ℕ) : Transition (Block V B) :=
  fun r i => evolve T (fun x => middle r x h) n i.val

/-- Repeating the center transition on three concatenated
blocks and taking the central block gives that same center
for every aggregate width and every slowdown. -/
theorem slowed_keep {B : ℕ} (h : 0 < B) (n : ℕ) :
    slowed (keep (V := V)) h n = keep := by
  funext r i
  have lo : ¬(i.val:ℤ) < 0 := by omega
  have hi : (i.val:ℤ) < B := by omega
  simp only [slowed,keep_evolve,middle,dite_eq_right lo,dite_eq_left hi,
    Int.toNat_natCast,Fin.eta,keep]

/-- For these transitions the exact obligation on the
implemented robust rule is to preserve the germ payload
in the indicated branch of 11.4. -/
theorem carries_iff {M : Rob S D} {g : S → Prop} {A : D → V} :
    carries M g A keep ↔ ∀ u s, Ten.produced M.L M.Tr u s → s ≠ M.L.vacancy.vac →
      g u.center → (∀ j, u.adjacent j = true) → A (M.L.det s) = A (M.L.det u.center) :=
  Iff.rfl

end
end Gacs.Paper.Eleven
