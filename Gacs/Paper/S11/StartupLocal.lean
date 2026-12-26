module

public import Gacs.Paper.S11.StartupLinked

/-! The observer never creates a new damaged point. Deciding whether to
retain one costs no additional observations. Beyond the initial ten upper
periods its complete inspection sees the ordinary stack at the lower level,
so the two stacks then agree, including on arbitrary real dates. -/

@[expose] public section

namespace Gacs.Paper.Ten
open MeasureTheory
open scoped Classical ENNReal
noncomputable section
open Seven (Paths MarkedRule)

theorem boot_sub (s t : Size) (D : Marks) : boot s t D ⊆ D :=
  fun _ h => h.1

theorem local_boot {s t : Size} {p : Point} {D E : Marks}
    (eq : ∀ z, inspect s t p z → (z ∈ D ↔ z ∈ E)) :
    p ∈ boot s t D ↔ p ∈ boot s t E := by
  have h := eq _ (inspect_self _ _ _)
  have back := fun z l => (eq z l).symm
  exact ⟨fun m => ⟨h.mp m.1,fun A i away a => m.2 A (same_island back i a) away a⟩,
    fun m => ⟨h.mpr m.1,fun A i away a => m.2 A (same_island eq i a) away a⟩⟩

/-- Any extra survivor outside the old lift belongs to a small island
touching the band. Even when the witness lies outside the queried window,
the survivor itself has both the lower and upper date margins. -/
theorem extra_date {s t : Size} {p : Point} {D : Marks}
    (h : p ∈ boot s t D) (extra : p ∉ lift s t D) :
    1+85*s.T < -p.2 ∧ -p.2 < 3*t.T+1+15*s.T := by
  have miss : ¬ ∀ A, Island s t D A → p ∉ A := fun a => extra ⟨h.1,a⟩
  push Not at miss
  obtain ⟨A,i,m⟩ := miss
  have touch : ¬ ∀ q ∈ A, ¬band s t q := fun away => h.2 A i away m
  push Not at touch
  obtain ⟨q,inA,lo,hi⟩ := touch
  have pos : 0 ≤ -q.2 := by
    by_contra! neg
    rw [Nat.floor_of_nonpos neg.le,Nat.cast_zero] at lo
    linarith [s.period]
  obtain ⟨l,r⟩ := (close_bounds (island_close i m inA)).2
  constructor <;> linarith [Nat.floor_le pos,Nat.lt_floor_add_one (-q.2)]

theorem View.boot_up {k : ℕ} {r : ℤ} {a : ℝ} {D : Paths k → Marks}
    (v : View D r a) (s t : Size) (scale : Step s t) :
    View (fun w => boot s t (D w)) (r+5*t.B+15*s.B) (a+5*t.T+15*s.T) := by
  intro w w' x h eq
  apply local_boot
  rintro ⟨z,k⟩ ⟨⟨p,u⟩,⟨f,g⟩⟩
  dsimp only at p u f
  have room : grip t.B ≤ 5*(t.B:ℤ) := by
    have wide := scale.wideW
    have pos := s.space
    unfold grip
    omega
  have same : ∀ n : ℕ, (n:ℝ) ≤ -k+a → ∀ y, z-r ≤ y → y ≤ z+r → w n y = w' n y :=
    fun n hn y l m => eq n (by linarith) y (by omega) (by omega)
  simpa only [neg_neg] using v w w' z (-k) same

variable {k : ℕ} (L : Scales) (Tr : MarkedRule k) (n : ℕ)

theorem startup_positive (w : Paths (k+1)) : positive (startup L Tr n w) := by
  induction n with
  | zero => exact base_positive Tr w
  | succ n ih => exact fun p h => ih p (boot_sub _ _ _ h)

theorem startup_view : View (startup L Tr n) (radius L n) (future L n) := by
  induction n with
  | zero => exact base_view Tr
  | succ n ih => exact ih.boot_up _ _ (L.step n)

theorem startup_obs : Observations (L.size n) (startup L Tr n) :=
  (startup_view L Tr n).observations (startup_positive L Tr n) _

theorem startup_late (w : Paths (k+1)) (p : Point)
    (late : 1+10*(L.size n).T ≤ -p.2) :
    p ∈ startup L Tr n w ↔ p ∈ islands L Tr n w := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [startup,islands]
    have old : p ∈ boot (L.size n) (L.size (n+1)) (startup L Tr n w) ↔
        p ∈ lift (L.size n) (L.size (n+1)) (startup L Tr n w) := by
      refine ⟨fun h => ?_,lift_boot⟩
      by_contra miss
      linarith [(extra_date h miss).2,(L.step n).bigH,(L.size n).period]
    rw [old]
    apply local_lift
    intro z h
    apply ih
    linarith [h.2.2,(L.step n).bigH,(L.size n).period]

theorem startupLocal : StartupLocal :=
  fun L Tr n => ⟨startup_view L Tr n,startup_obs L Tr n,startup_late L Tr n⟩

end
end Gacs.Paper.Ten
