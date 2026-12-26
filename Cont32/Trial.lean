module

public import Cont32.Floor

/-! The random trial over any ground, and the few facts by which §20 and §21 read the
physical row. The coins of §7 are replaced by coins that settle at a random row. -/

@[expose] public section

namespace Moved.Gacs.Paper.Seven
open MeasureTheory Cont32 _root_.Gacs.Paper _root_.Gacs.Paper.Seven
open _root_.Gacs.Paper.Seven.Wide (Noise)
open _root_.Gacs.Strong (Word)
open scoped Classical ENNReal
noncomputable section
variable (G : Ground) {q : ℕ} {P : Noise q} {V : Region} {ι α : Type}

/-- The noise has the marked rule in it. -/
def Nearby (Tr : MarkedRule q) (Q : Noise (G.raw q)) (ε : ℝ) := G.near Tr Q ε

def Toss (_ : Ground) {q : ℕ} (P : Noise q) (V : Region) (U : Paths q → Region) (t p : ℝ≥0∞) (K : Process q) : Prop :=
  Cont32.Toss P V U t p K
variable {U : Paths q → Region} {t p : ℝ≥0∞} {K : Process q}
theorem Toss.meas (h : Toss G P V U t p K) : ∀ n, Measurable (K n) := Cont32.Toss.meas h
theorem Toss.initial (h : Toss G P V U t p K) : ∀ w, K 0 w = t := Cont32.Toss.initial h
theorem Toss.support (h : Toss G P V U t p K) : uses V K := Cont32.Toss.support h
theorem Toss.alloc (h : Toss G P V U t p K) : allocated K U := Cont32.Toss.alloc h
theorem Toss.budget (h : Toss G P V U t p K) (l : p ≤ t) : Budget P V t K := Cont32.Toss.budget h l
theorem Toss.mono {V' : Region} {U' : Paths q → Region} (h : Toss G P V U t p K) (a : V ⊆ V')
    (b : ∀ w, U w ⊆ U' w) : Toss G P V' U' t p K := Cont32.Toss.mono h a b
theorem stake_budget {I : Finset ι} {C : ι → Process q} {R : ι → Paths q → Region}
    (h : ∀ i ∈ I, Toss G P V (R i) t p (C i))
    (sep : ∀ w, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (R i w) (R j w))
    (num : ∀ k ≤ I.card, ((2^k-1 : ℕ) : ℝ≥0∞) * p^k ≤ 1 - (1-t)^k) {a : ℝ≥0∞} (la : a ≤ 1) :
    Budget P V (1 - a * (1-t)^I.card) (stake a I C) := Cont32.stake_budget h sep num la
def tossed (_ : Ground) {q : ℕ} (P : Noise q) (V : Region) (t p : ℝ≥0∞) (E : Set (Paths q)) := Cont32.tossed P V t p E
theorem no_toss (V : Region) : tossed G P V t p ∅ := Cont32.no_toss V
theorem tossed.widen {V' : Region} {E E' : Set (Paths q)} (h : tossed G P V t p E) (a : V ⊆ V')
    (e : E' ⊆ E) : tossed G P V' t p E' := Cont32.tossed.widen h a e
theorem toss_chosen {J : Interval} (S : Selector (filtration q) J α)
    {R : Condition α → Region} {E : Condition α → Set (Paths q)}
    (h : ∀ c, tossed G P (R c) t p (E c)) (sub : ∀ c, R c ⊆ region c.2)
    (fits : ∀ w, region (S.choose w).2 ⊆ V) :
    ∃ K, Toss G P V (fun w => R (S.choose w)) t p K ∧ pays K {w | w ∈ E (S.choose w)} :=
  Cont32.toss_chosen S h sub fits
end
end Moved.Gacs.Paper.Seven

namespace Moved.Gacs.Paper.SelfOrg
open MeasureTheory Cont32 _root_.Gacs.Paper _root_.Gacs.Paper.SelfOrg _root_.Gacs.Paper.Eleven
open _root_.Gacs.Strong (Word read line)
open scoped Classical ENNReal
noncomputable section
variable (G : Ground)

/-- The two dwell bounds of the ground are close enough for the number of slots of the design. -/
def Fine (f : Layout) : Prop := 80000*(2*f.K+1)*G.up ≤ (80000*(2*f.K+1)+1)*G.lo

abbrev Sample (b : Bottom) := Seven.Paths (G.raw b.q)

structure Trial (b : Bottom) (c : ℝ) where
  msg : Word 1
  η : ℝ
  pos : 0 < η
  small : η ≤ limit c b.plan
  ratio : ℝ
  ratio_pos : 0 < ratio
  ratio_le : ratio ≤ 1
  matrix : _root_.Gacs.Paper.Seven.Wide.Noise (G.raw b.q)
  actual : Seven.Nearby G b.tr matrix (ratio*η^2)
  fine : Fine G b.plan
  μ : Measure (Seven.Paths (G.raw b.q))
  runs : _root_.Gacs.Strong.Rectangles line matrix.table (G.init (b.init msg)) matrix.rate μ

variable {b : Bottom} {c : ℝ}
instance prob (m : Trial G b c) : IsProbabilityMeasure m.μ := m.runs.1

theorem Trial.near (m : Trial G b c) : Seven.Nearby G b.tr m.matrix m.η := by
  refine G.near_mono m.actual ?_
  have one := m.small.trans (limit_bounds c b.plan).2.2.1
  exact (mul_le_of_le_one_left (sq_nonneg _) m.ratio_le).trans (by nlinarith [m.pos])

/-- The color shown by the simulated letter. -/
def wrong (b : Bottom) (s : Word 1) (x : ℤ) (t : ℕ) : Set (Sample G b) :=
  {w | read b.color (G.out (w t x)) ≠ s}

def starts (m : Trial G b c) : Set (Sample G b) := {w | w 0 = fun _ => G.init (b.init m.msg)}

end
end Moved.Gacs.Paper.SelfOrg
