module

public import Short22.EndFrame
public import Bind22.EndPhase
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! The marks of `Front.quiet_before` for a band at a wall. A mark is a pitch that keeps its member from the start s
until its first loss, and its date is that loss. The conclusion of `wall_right` / `wall_left` then is `near₀`, and
`own` asks only that a worn loss is a first loss. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Front
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open scoped Classical
noncomputable section
variable {L R n : ℤ} {h s E Z F w w' : ℝ} {M : ℤ → ℝ → Prop} {A : ℤ → ℝ → ℕ} {D₀ : ℤ → ℝ → ℝ → Prop}

/-- Pitch n keeps its member from s until w and loses it at w. -/
def FirstAt (s : ℝ) (M : ℤ → ℝ → Prop) (D₀ : ℤ → ℝ → ℝ → Prop) (n : ℤ) (w : ℝ) : Prop :=
  (∃ t, D₀ n t w) ∧ s < w ∧ ∀ u, s ≤ u → u < w → M n u

theorem FirstAt.once (gone : ∀ {n t w}, D₀ n t w → ¬M n w) (a : FirstAt s M D₀ n w) (b : FirstAt s M D₀ n w') :
    w = w' := by
  obtain ⟨⟨t,d⟩,sw,m⟩ := a
  obtain ⟨⟨t',d'⟩,sw',m'⟩ := b
  rcases lt_trichotomy w w' with lt|eq|lt
  · exact absurd (m' w sw.le lt) (gone d)
  · exact eq
  · exact absurd (m w' sw'.le lt) (gone d')

/-- The pitches of the band that have a first loss. -/
def marks (L R : ℤ) (s : ℝ) (M : ℤ → ℝ → Prop) (D₀ : ℤ → ℝ → ℝ → Prop) : Finset ℤ :=
  (Finset.Ico L R).filter fun n => ∃ w, FirstAt s M D₀ n w

/-- The date of the first loss. -/
def markDate (s : ℝ) (M : ℤ → ℝ → Prop) (D₀ : ℤ → ℝ → ℝ → Prop) (n : ℤ) : ℝ :=
  if h : ∃ w, FirstAt s M D₀ n w then h.choose else 0

theorem FirstAt.mark (band : ∀ {n t w}, D₀ n t w → L ≤ n ∧ n < R) (gone : ∀ {n t w}, D₀ n t w → ¬M n w)
    (a : FirstAt s M D₀ n w) : n ∈ marks L R s M D₀ ∧ markDate s M D₀ n = w := by
  have ex : ∃ w, FirstAt s M D₀ n w := ⟨w,a⟩
  obtain ⟨t,d⟩ := a.1
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (band d),ex⟩,?_⟩
  unfold markDate
  rw [dite_eq_left ex]
  exact FirstAt.once (M:=M) (D₀:=D₀) gone ex.choose_spec a

/-- A mark with its date at most x is a pitch that had its first loss by x. -/
theorem mark_used {x : ℝ} (hn : n ∈ marks L R s M D₀) (le : markDate s M D₀ n ≤ x) :
    ∃ w, FirstAt s M D₀ n w ∧ w ≤ x := by
  have ex := (Finset.mem_filter.mp hn).2
  unfold markDate at le
  rw [dite_eq_left ex] at le
  exact ⟨_,ex.choose_spec,le⟩

/-- `near₀` of `quiet_before` from the conclusion of `wall_right` / `wall_left`. -/
theorem feed_near (pos : 0 < h) (band : ∀ {n t w}, D₀ n t w → L ≤ n ∧ n < R)
    (gone : ∀ {n t w}, D₀ n t w → ¬M n w)
    (toll : ∀ {n t w}, D₀ n t w → w+18000*h ≤ E → (∀ u, s ≤ u → u < w → M n u) ∨
      (∃ m t' w', D₀ m t' w' ∧ Paid s M A m w' ∧ w' ≤ w+11300*h ∧ w ≤ w'+22900*h) ∨
      (w ≤ Z+29000*h ∧ Z ≤ w+22700*h)) (FE : F+18000*h ≤ E) :
    ∀ w, (∃ n t, D₀ n t w) → s < w → w ≤ F →
      (∃ i ∈ marks L R s M D₀, markDate s M D₀ i ≤ w+11300*h ∧ w ≤ markDate s M D₀ i+22900*h) ∨
      (w ≤ Z+29000*h ∧ Z ≤ w+22700*h) := by
  rintro w ⟨n,t,d⟩ sw wF
  rcases toll d (by linarith) with a|⟨m,t',w',d',paid,lo,hi⟩|c
  · obtain ⟨mem,eq⟩ := FirstAt.mark (M:=M) (D₀:=D₀) band gone ⟨⟨t,d⟩,sw,a⟩
    exact .inl ⟨n,mem,by rw [eq]; linarith,by rw [eq]; linarith⟩
  · obtain ⟨u,su,uw,-⟩ := paid.2
    obtain ⟨mem,eq⟩ := FirstAt.mark (M:=M) (D₀:=D₀) band gone ⟨⟨t',d'⟩,su.trans_lt uw,paid.1⟩
    exact .inl ⟨m,mem,by rw [eq]; exact lo,by rw [eq]; exact hi⟩
  · exact .inr c

/-- `quiet_before` with the marks of a wall band. Left open: `late`, `fast`, `few`, `apart`, and that a worn loss is a
first loss. -/
theorem feed_quiet {N Far : ℕ} {Worn : ℝ → Prop} (pos : 0 < h) (band : ∀ {n t w}, D₀ n t w → L ≤ n ∧ n < R)
    (gone : ∀ {n t w}, D₀ n t w → ¬M n w)
    (toll : ∀ {n t w}, D₀ n t w → w+18000*h ≤ E → (∀ u, s ≤ u → u < w → M n u) ∨
      (∃ m t' w', D₀ m t' w' ∧ Paid s M A m w' ∧ w' ≤ w+11300*h ∧ w ≤ w'+22900*h) ∨
      (w ≤ Z+29000*h ∧ Z ≤ w+22700*h)) (FE : F+18000*h ≤ E)
    (first : ∀ x, (∃ w, (∃ n t, D₀ n t w) ∧ x < w ∧ w ≤ F) →
      ∃ w, (∃ n t, D₀ n t w) ∧ x < w ∧ w ≤ F ∧ ∀ w', (∃ n t, D₀ n t w') → x < w' → w ≤ w')
    (count : (marks L R s M D₀).card ≤ N) (N19 : N ≤ 19)
    (late : ∀ x w, s ≤ x → x+22700*h < Z → (∃ n t, D₀ n t w) → x < w → w ≤ F →
      (∀ w', (∃ n t, D₀ n t w') → x < w' → w ≤ w') →
      x+(seat N ((marks L R s M D₀).filter (x < markDate s M D₀ ·)).card:ℝ)*h < w → Worn w)
    (own : ∀ w, Worn w → s < w → w ≤ F → ∃ n, FirstAt s M D₀ n w)
    (few : ∀ S : Finset ℝ, (∀ o ∈ S, Worn o ∧ s < o ∧ o ≤ F) → S.card ≤ 4)
    (apart : ∀ a b c, Worn a → Worn b → Worn c → s < a → a < b → b < c → c ≤ F → a+1525000*h ≤ c)
    (fast : ∀ x w, s ≤ x → Z+29000*h ≤ x → (∃ n t, D₀ n t w) → x < w → w ≤ F →
      (∀ w', (∃ n t, D₀ n t w') → x < w' → w ≤ w') →
      w ≤ x+(refit N Far ((marks L R s M D₀).filter (x < markDate s M D₀ ·)).card:ℝ)*h)
    (room : s+(due N Far N 0:ℝ)*h ≤ F) :
    ∃ x, s ≤ x ∧ x+276100*h ≤ F ∧ ∀ w, (∃ n t, D₀ n t w) → x < w → x+276100*h < w :=
  quiet_before (Loss:=fun w => ∃ n t, D₀ n t w) (I:=marks L R s M D₀) (D:=markDate s M D₀) (Z:=Z) pos first
    (feed_near (M:=M) (D₀:=D₀) (A:=A) pos band gone toll FE) fast count N19 late
    (fun w ww sw wF => by
      obtain ⟨n,a⟩ := own w ww sw wF
      obtain ⟨mem,eq⟩ := FirstAt.mark (M:=M) (D₀:=D₀) band gone a
      exact .inl ⟨n,mem,by rw [eq],by rw [eq]; linarith⟩) few apart room
end
end Gacs.Paper.Frontier.Front
