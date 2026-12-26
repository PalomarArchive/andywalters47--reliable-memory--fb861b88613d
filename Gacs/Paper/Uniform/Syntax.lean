module

public import Gacs.Paper.Uniform.Totals

/-! I → §9.2. Static sufficient conditions for the actual
instruction set. No condition mentions a computed answer,
successful path, old neighborhood or guard outcome. -/

@[expose] public section

namespace Gacs.Paper.Uniform
open Nine Process Reader
open Strong (Triple)
noncomputable section
variable {m q : ℕ} {F : Params} {r : Triple q}

def low (F : Params) : Endpoint → ℕ
  | .literal i => i
  | .frame i => asNat (F[i]?.getD [])
  | .indirect _ _ => 0

def high (F : Params) : Endpoint → ℕ
  | .literal i => i
  | .frame i => asNat (F[i]?.getD [])
  | .indirect _ s => 2^(s.past-s.first)-1

def declared (q : ℕ) (F : Params) (s : Slice) :=
  available q F s.first ∧ available q F s.past ∧ high F s.first ≤ q ∧ high F s.past ≤ q

def minimum (F : Params) (a : Slice) := low F a.past - high F a.first
def maximum (F : Params) (a : Slice) := high F a.past - low F a.first

/-- Scalar Param writes have one bit. Copy is allowed when the
first source fills the target. Other results are computed at the
target's full width by construction. -/
def fullWidth (F : Params) (I : Instruction) :=
  match I.op with
  | .param _ _ => maximum F I.target ≤ 1
  | .copy => match I.args with
    | [] => maximum F I.target = 0
    | a :: _ => I.target = a.field ∨ maximum F I.target ≤ minimum F a.field
  | _ => True

structure Declared (q : ℕ) (F : Params) (I : Instruction) : Prop where
  tests : ∀ a ∈ I.tests, ∀ v ∈ a.1, declared q F v.2.field
  args : ∀ v ∈ I.args, declared q F v.field
  target : declared q F I.target
  names : namedOp (fun s => declared q F s.field) F I.op
  fill : fullWidth F I

def wellFormed (P : Rules) (F : Params) (q : ℕ) := ∀ I ∈ P, Declared q F I

private theorem position (r : Triple q) (F : Params) (e : Endpoint) :
    low F e ≤ index r (resolve F e) ∧ index r (resolve F e) ≤ high F e := by
  cases e with
  | literal i => exact ⟨le_rfl,le_rfl⟩
  | frame i => exact ⟨le_rfl,le_rfl⟩
  | indirect j a =>
    have u : asNat (bits (cell r j) a.first a.past) < 2^(a.past-a.first) :=
      word_fits _ (by simp [bits])
    exact ⟨Nat.zero_le _,Nat.le_sub_one_of_lt u⟩

private theorem declared.fits (e : declared q F a) (h : q ≤ m) :
    fitsSlice m F r a := by
  have bound (b : Endpoint) (l : available q F b) (u : high F b ≤ q) :
      Reader.fits m F r b := by
    refine ⟨?_,(position r F b).2.trans (u.trans h)⟩
    cases b with
    | indirect _ _ => exact ⟨l.1.trans h,l.2.trans h⟩
    | _ => exact l
  exact ⟨bound _ e.1 e.2.2.1,bound _ e.2.1 e.2.2.2⟩

private theorem span_width (a : Slice) (r : Triple q) (F : Params) :
    let b := span (locate F a) r
    minimum F a ≤ b.past-b.first ∧ b.past-b.first ≤ maximum F a := by
  have x := position r F a.first
  have y := position r F a.past
  simp only [minimum,maximum,span,locate]
  omega

theorem instruction_fits {P : Rules} {I : Instruction} (u : Declared q F I) (i : I ∈ P)
    (e : (rules.write P).length+q ≤ m) (r : Triple q)
    (space : 2*(reserve I.op * budget F q)+1 ≤ m) :
    Allowed m F r I := by
  have h : q ≤ m := by omega
  refine ⟨fun a g => ⟨fun t l => (u.tests a g t l).fits h,?_⟩,
    u.target.fits h,fun v d => (u.args v d).fits h,?_,space⟩
  · exact guard_fit _ _ _ ((Nat.add_le_add_right (guard_in_program i g) q).trans e)
  have v := u.names
  cases k : I.op <;> rw [k] at v
  all_goals try exact v
  obtain ⟨a,x,d,z⟩ := v
  exact ⟨a,x,d,z.mono (fun _ g => declared.fits g h)⟩

theorem instruction_filled {P : Rules} {I : Instruction} (u : Declared q F I) (r : Triple q) :
    filled P F r I := by
  intro _
  have hi : Nine.width (specialize F I) r ≤ maximum F I.target := (span_width I.target r F).2
  have w := u.fill
  unfold fullWidth at w
  rw [rhs,argument_eq]
  change _ ≤ (Nine.calculate _ _ _ _ r I.op).length
  cases k : I.op <;> rw [k] at w <;> simp [Nine.calculate,binary]
  case param => exact hi.trans w
  case copy =>
    cases e : I.args with
    | nil =>
      rw [e] at w
      exact hi.trans (show maximum F I.target = 0 from w).le |>.trans (Nat.zero_le _)
    | cons a xs =>
      rw [e] at w
      have a₀ := u.args a (by simp [e])
      let s := span (locate F a.field) r
      have v : s.past ≤ q := (position r F a.field.past).2.trans a₀.2.2.2
      change _ ≤ (bits (cell r a.side) s.first s.past).length
      rw [slice_size _ _ _ v]
      rcases w with h|h
      · change (span (locate F I.target) r).past - (span (locate F I.target) r).first ≤ _
        rw [h]
      exact hi.trans (h.trans (span_width a.field r F).1)

end
end Gacs.Paper.Uniform
