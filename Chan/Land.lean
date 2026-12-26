module

public import Chan.Arm

/-! **The land of an arm.** One record for the whole stretch in front of the root, stated once for all pitches. From it and the
fields of the current sender each step of the arm follows. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Chan
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control Gap15
open Ten (Input Rob)
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {M : Rob S D} {z : Law s M} {h : History ℤ S} {o x y : ℤ} {a b t : Time} {k : Bool} {c N m : ℕ}

/-- The sites strictly ahead of the root, up to pitch N+3. -/
def zone (B : ℕ) (o : ℤ) (k : Bool) (N : ℕ) (y : ℤ) : Prop :=
  if k then o < y ∧ y < o+(N+3)*B else o-(N+3)*B < y ∧ y < o

/-- The body which the arm crosses: strictly ahead of the root, before pitch N+1. Beyond it another body may stand. -/
def landIn (B : ℕ) (o : ℤ) (k : Bool) (N : ℕ) (y : ℤ) : Prop :=
  if k then o < y ∧ y < o+(N+1)*B else o-(N+1)*B < y ∧ y < o

/-- The next cell gets a legal address from the sender. -/
def fits (i : Input (Control.S s)) (k : Bool) : Prop :=
  ∃ b : slot i (!k) ∈ Set.Ico (-(2*(s.Q:ℤ))) (3*(s.Q:ℤ)),
    Twelve.legal (animate (cells i).center ((cells i).side (!k)) (.channel (!!k)) ⟨slot i (!k),b⟩).toHead ∧
      Fourteen.compatible ((cells i).side (!k)) (!k) (.channel (!!k))

/-- Pitch m is a steady growth sender from b on: its state, each word it can write, and the address it hands on. -/
structure Sends (z : Law s M) (h : History ℤ S) (o : ℤ) (k : Bool) (m : ℕ) (b t : Time) : Prop where
  ready : ∀ q, b ≤ q → q ≤ t → Ready (z.cell (h (pitchAt M o k m) q)) k
  wish : ∀ q, b ≤ q → q ≤ t → ∀ v, M.L.present v →
    Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h q) (pitchAt M o k m)) v → (z.cell v).2.wish k = .channel k
  fits : ∀ q, b ≤ q → q ≤ t → M.L.present (h (pitchAt M o k (m+1)) q) → Chan.fits (z.look h (pitchAt M o k (m+1)) q) k

structure Land (z : Law s M) (h : History ℤ S) (o : ℤ) (k : Bool) (N : ℕ) (a t : Time) : Prop where
  pass : passed M h
  legal : Regular M.L.vacancy M.B h
  ratio : 2*M.P.upper ≤ 3*M.P.lower
  vacancy : ∀ v, ¬M.L.present v → v ∉ M.L.bad → M.L.vacancy.vac ∉ M.L.bad
  rule : vacantRule (fun v => Control.raw (z.cell v)) M
  clear : ∀ y, (y = o ∨ zone M.B o k N y) → ∀ q, a ≤ q → q ≤ t → guard M h y q true
  arms : ∀ y, zone M.B o k N y → ∀ q, a < q → q ≤ t → Ten.birth M.L h y q →
    (∃ i, issuedBy z h y q i) ∨ Ten.isolatedBefore M.L M.B h y q
  new : ∀ y, zone M.B o k N y → ∀ q, a ≤ q → q ≤ t → Ten.birth M.L h y q →
    firstRead (z.at' h y q) ∧ (z.at' h y q).req (!k) = unloaded
  -- no wish toward the arm as strong as the arm's own
  wishes : ∀ y, zone M.B o k N y → ∀ q, a ≤ q → q ≤ t → M.L.present (h y q) → mild k ((z.at' h y q).wish (!k))
  -- on the grid of the arm: its own cells or weaker ones; off the grid: weaker ones
  kinds : ∀ y, landIn M.B o k N y → ∀ q, a ≤ q → q ≤ t → M.L.present (h y q) →
    mild k (z.at' h y q).kind ∨ ((M.B:ℤ) ∣ y-o ∧ (z.at' h y q).kind = .channel k)
  young : ∀ y, zone M.B o k N y → ∀ q, a ≤ q → q ≤ t → M.L.present (h y q) → (z.at' h y q).kind = .germ →
    (Control.actor (z.cell (h y q))).wish (!k) = .germ → (z.at' h y q).core.val.age.val+48 < s.U
  -- only for an arm to the left: no cell ahead shows the claim of an arm to the right
  hush : k = false → ∀ y, zone M.B o k N y → ∀ q, a ≤ q → q ≤ t → ¬pressed' (z.at' h y q) k
  -- only for an arm to the right: no cell in its way is about to finish as an arm to the left
  os : ∀ y, landIn M.B o k N y → ∀ q, a ≤ q → q ≤ t → yields k (z.at' h y q)

theorem inner_strip (m1 : m+1 ≤ N) (g : y = pitchAt M o k (m+1) ∨ Seventeen.strip (pitchAt M o k (m+1)) M.B k y) :
    landIn M.B o k N y := by
  have B := M.width
  have q : ((m+1:ℕ):ℤ)*M.B ≤ (N:ℤ)*M.B := mul_le_mul_of_nonneg_right (by exact_mod_cast m1) (by positivity)
  have p : (M.B:ℤ) ≤ ((m+1:ℕ):ℤ)*M.B := by
    have : (1:ℤ)*M.B ≤ ((m+1:ℕ):ℤ)*M.B := mul_le_mul_of_nonneg_right (by push_cast; omega) (by positivity)
    simpa using this
  have e : ((N:ℤ)+1)*M.B = N*M.B+M.B := by ring
  cases k <;> simp only [landIn,pitchAt,Seventeen.strip,Bool.false_eq_true,ite_false,ite_true] at g ⊢ <;> rw [e] <;> omega

theorem strip_off (g : Seventeen.strip (pitchAt M o k m) M.B k y) : ¬(M.B:ℤ) ∣ y-o := by
  have B := M.width
  rintro ⟨c,e⟩
  have B' : (0:ℤ) < M.B := by exact_mod_cast B
  cases k <;> simp only [pitchAt,Seventeen.strip,Bool.false_eq_true,ite_false,ite_true] at g
  · have l : (M.B:ℤ)*(-m-1) < M.B*c := by rw [←e]; nlinarith [g.1,g.2]
    have u : (M.B:ℤ)*c < M.B*(-m) := by rw [←e]; nlinarith [g.1,g.2]
    have := lt_of_mul_lt_mul_left l B'.le
    have := lt_of_mul_lt_mul_left u B'.le
    omega
  · have l : (M.B:ℤ)*m < M.B*c := by rw [←e]; nlinarith [g.1,g.2]
    have u : (M.B:ℤ)*c < M.B*(m+1) := by rw [←e]; nlinarith [g.1,g.2]
    have := lt_of_mul_lt_mul_left l B'.le
    have := lt_of_mul_lt_mul_left u B'.le
    omega

end
end Gacs.Paper.SteadyBirth.Chan
