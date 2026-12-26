module

public import Gacs.Paper.S20.Control
public import Gacs.Paper.Amplifier.Clean

/-! Consumer F, all deterministic 20.2,
20.3, 20.7 and 20.8 conclusions to E.
A transcript has an executed strip and
the physical votes. It does not include
a successful upper-level transition. -/

@[expose] public section

namespace Gacs.Paper.Twenty

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} (p : Source) (f : Frame s A)
    (r : Reader s L A) (h : History ℤ L.S)
    {x : ℤ} {a u v : Time}

structure Work (x : ℤ) (a u v : Time) where
  input : Ten.Input A.S
  localValue : input.center = fromRow r h x u
  clean : Ten.clean A.L input
  output : A.S
  run : Strip p f input output
  final : finish r h x a v output

def evaluation (cfg : compiled p f) (law : instruction p f) (b : prior r h x u)
    (w : Work p f r h x a u v) : Evaluation r h x a v u where
  read := w.input
  home := w.localValue.trans b.2.2.symm
  clean := w.clean
  output := w.output
  interpreter := executed p f cfg law w.clean w.run
  final := w.final

/-- The direct test uses an actual subset
of the wide test, with identical time cuts. -/
theorem direct (g : guarded r h x a true) : guarded r h x a false := by
  rintro t b ⟨y,l,k⟩
  exact g _ b ⟨_,Ten.smaller _ _ l,k⟩

/-- §20.2 needs one reading of the two sides at a common permitted
time. The trial-log lemma read_together is a sufficient way to prove this.
A physical latch may establish the same reading directly. -/
structure Played (c : Controls r) (M : Ten.Rob L.S L.D) : Prop where
  exchange : handover r h
  clock : Clock r h c M
  work : ∀ x a u v, guarded r h x a false → paired r h x a u v →
    ∀ b : prior r h x u, ∃ w : Work p f r h x a u v, guarded r h x a true →
      ∀ cfg law, commonRead r h x a v u (evaluation p f r h cfg law b w)
  birth : ∀ x a v, guarded r h x a true → newborn r h x a v →
    found r h x v → ∃ k : Spawn r h x v, guarded r h x a true →
      (∃ j, fromArm r h k j) ∨ fromGerm r h x v
  attempted : ∀ x a, guarded r h x a true → FixedPlay r h x a

variable (c : Controls r) (M : Ten.Rob L.S L.D)

/-- From the issued strip transcripts,
mail, packet initializations, growth and
clock paths, obtain every deterministic
check in one adjacent-level simulation.
The computation, schedule and layout
hypotheses are left visible. -/
theorem checks (d : discrete h) (o : Regular L.L.vacancy s.B h)
    (k : Played p f r h c M) (cfg : compiled p f) (law : instruction p f)
    (blankLetter : standard r) (time : M.P.lower = s.low)
    (N : Ten.Rob A.S A.D) (l : N.L = A.L) (b : N.B = s.next.B)
    (t : N.P = times s) (z : N.Tr = A.Tr) :
    Computed N (decoded r h) := by
  have full := Nineteen.regular r h d
  have safe : protectedReads r h := fun _ _ => Nineteen.transparent r h d o k.exchange
  constructor <;> simp only [l,b,t,z]
  · exact full
  · intro x a guard u v pair
    have h₀ := snapshot r h d safe guard pair
    obtain ⟨w,_⟩ := k.work x a u v guard pair h₀
    exact legal_pair r h x a v u d safe guard pair (evaluation p f r h cfg law h₀ w)
  · intro x a guard v birth
    have p₀ := locate r h d safe blankLetter guard birth
    obtain ⟨m,_⟩ := k.birth x a v guard birth p₀
    exact born_step r h p₀ m
  · intro x a guard v birth
    have p₀ := locate r h d safe blankLetter guard birth
    obtain ⟨m,g⟩ := k.birth x a v guard birth p₀
    rcases g guard with ⟨j,y⟩|y
    · exact Or.inl ⟨j,arm_origin r h d p₀ m y⟩
    exact Or.inr (germ_origin r h d y)
  · exact minimum r h c M time k.clock
  · exact maximum r h c M d k.clock
  · intro x a guard u v pair
    have h₀ := snapshot r h d safe guard pair
    obtain ⟨w,e⟩ := k.work x a u v (direct r h guard) pair h₀
    exact atomic_pair r h x a v u d safe (direct r h guard) pair
      (evaluation p f r h cfg law h₀ w) (e guard cfg law)
  exact fun x a g => grows_fixed r h x a d (k.attempted _ _ g)

end
end Gacs.Paper.Twenty

