module

public import Gacs.Paper.S17.TipReserve

/-! §17.2. Influence up to an actual end of a healthy body, without a test beyond that body. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

/-- A radius restricted to the actual pitches. The charge left in
the age inequality will pay every remaining physical read. -/
def tipIn (s : Level) (i m k : ℕ) := k < s.Q ∧ around i m k

theorem tipIn.relax {s : Level} {n : ℕ} (z : tipIn s i m k) (l : m ≤ n) :
    tipIn s i n k := ⟨z.1,z.2.weaken l⟩

def roomFor (s : Level) (m k : ℕ) := k+m+s.Q/2+1<s.U

structure TipBand (j : Stage p d) (x : ℤ) (i m : ℕ) (t : Time) : Prop where
  life : ∀ k, tipIn j.s i m k → member j.A (Nineteen.place j.s x k) t
  atPitch : ∀ k, tipIn j.s i m k → Twelve.index (stateRow j.r j.h x t k).toHead = k
  paid : ∀ k, tipIn j.s i m k → roomFor j.s m (stateRow j.r j.h x t k).age.val
  edge : ∀ k, tipIn j.s i m k → tipIn j.s i m (k+1) →
    siblings (stateRow j.r j.h x t k) (stateRow j.r j.h x t (k+1)) true

def testedTip (j : Stage p d) (x : ℤ) (i m : ℕ) (a b : Time) :=
  ∀ k, tipIn j.s i m k → ∀ w ∈ Set.Icc a b, guard j.M j.h (Nineteen.place j.s x k) w true

theorem TipBand.starts {l : ℕ} (c : Core j.s i)
    (row : members j.r j.h x t) (young : j.belowAt x i t) :
    j.TipBand x l 500000000 t :=
  ⟨fun k h => (row.2.2 k h.1).2, fun k h => row.1.2 k h.1,
    fun _ h => initial_reserve c row young h.1,fun k _ h => row.1.1.2 k h.1⟩

theorem roomFor.early {s : Level} (q : roomFor s m k) : k < s.U-1 := by
  unfold roomFor at q
  omega

theorem TipBand.pair (q : j.TipBand x i m t) (k : ℕ) (l : tipIn j.s i m k)
    (r : tipIn j.s i m (k+1)) :
    common (stateRow j.r j.h x t k) (stateRow j.r j.h x t (k+1)) := by
  rcases (q.edge _ l r).2.2.1 with h|h
  · exact h.1
  rcases h.crossing with h|h
  · exact False.elim ((q.paid _ r).early.ne h.2.2)
  exact False.elim ((q.paid _ l).early.ne h.2.2)

theorem TipBand.sub {n : ℕ} (q : j.TipBand x i m t) (l : n ≤ m) :
    j.TipBand x i n t := by
  refine ⟨fun k h => q.life k (h.relax l),fun k h => q.atPitch k (h.relax l),?_,
    fun k u v => q.edge k (u.relax l) (v.relax l)⟩
  intro k h
  have w := q.paid k (h.relax l)
  unfold roomFor at *
  omega

end Stage

end
end Gacs.Paper.Frontier
