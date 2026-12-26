module

public import Gacs.Paper.S10.RestorationStack

/-! Constants in (12.5),(13.4),(15.1) compared to the
literal damage geometry. Boards #4063–4064. The example
is a regular history for the count of affected positions,
without a claim of an entire robust law. -/

@[expose] public section

namespace Gacs.Paper.Twelve

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open Ten (Alphabet Marks Island Size affects point)

def islandSize : ℕ := 15
def delta : ℕ := 21
def healSpan := 2 * delta + 1
/-- How far a repair marker travels from its tip. Markers beyond `delta` have no hold timer. -/
def reach : ℕ := 3 * delta

def patchSize : Size := ⟨2,1,by decide,by norm_num⟩
def patchLetters : Alphabet (Bool × Bool) Bool where
  vacancy := ⟨{s | s.1 = true},(true,false),rfl⟩
  bad := {(true,true)}
  holes := by rintro s e; change s = _ at e; subst s; rfl
  latent := ∅
  sleeping _ h := False.elim h
  fields := Equiv.refl _

def patchRows : Rows ℤ (Bool × Bool) := fun n x =>
  (decide (x % 2 ≠ 0),decide (n = 100 ∧ 0 ≤ x ∧ x < 30))

def patch := hold patchRows
def marks := Ten.damage patchLetters.bad patch

/-- Every even site has a cell throughout. All other
sites are vacant and may carry Bad. -/
theorem occupied_patch (x : ℤ) (t : Time) :
    patchLetters.present (patch x t) ↔ x % 2 = 0 := by
  change (¬decide (x % 2 ≠ 0) = true) ↔ _
  simp

/-- The example is a regular right-continuous history
with legal, disjoint two-site bodies. -/
theorem patch_regular : Regular patchLetters.vacancy 2 patch := by
  refine ⟨?_,right_discrete (held_discrete _),finite_discrete (held_discrete _)⟩
  intro t x y a b lt
  have := (occupied_patch x t).mp a
  have := (occupied_patch y t).mp b
  omega

/-- Under the printed 15B criterion all the damage in [100,101)
forms one island for every upper size. This example is about the printed
bound, not the tightened spatial criterion used for deletion. -/
theorem patch_island (t : Size) : Ten.PrintedIsland patchSize t marks marks := by
  refine ⟨Set.Subset.rfl,⟨(0,-105),?_⟩,(Ten.far_iff ..).mpr fun _ _ _ d _ => d⟩
  rintro _ ⟨x,u,rfl,b⟩
  have m : decide (⌊u⌋₊ = 100 ∧ 0 ≤ x ∧ x < 30) = true := congrArg Prod.snd
    (show patch x u = (true,true) from b)
  obtain ⟨a,l,h⟩ := of_decide_eq_true m
  obtain ⟨d,e⟩ := (Nat.floor_eq_iff zero_le).mp a
  have y := NNReal.coe_le_coe.mpr d
  have z := NNReal.coe_lt_coe.mpr e
  push_cast at y z
  change Restore.slab (15*2) 0 x ∧ Ten.run (15*1) (-105) (-(u:ℝ))
  exact ⟨⟨l,h⟩,by unfold Ten.run; constructor <;> linarith⟩

/-- All fifteen consecutive bases are occupied and
directly affected at the same time in Definition 10.15. -/
theorem many_direct (i : ℕ) (small : i < 15) :
    patchLetters.present (patch (2*i) 100) ∧ affects patchLetters 2 patch (2*i) 100 false := by
  refine ⟨(occupied_patch ..).mpr (by omega),2*i+1,?_,?_⟩
  · rw [Ten.in_I]; norm_num; omega
  · change patch (2*i+1) 100 = (true,true)
    simp only [patch,hold,patchRows,Prod.mk.injEq,decide_eq_true_iff]
    norm_num
    omega

def touched (s : Size) (A : Marks) (j : Bool) (x : ℤ) :=
  ∃ y ∈ Ten.I s.B x j, ∃ t, (y,t) ∈ A

/-- Two affected positions are separated by less than
13.2B directly and less than 19.2B through neighbors. -/
theorem diameter {s t : Size} {D A : Marks} (a : Island s t D A) {x y : ℤ} {j : Bool}
    (l : touched s A j x) (r : touched s A j y) :
    10*(y-x) < (if j then 192 else 132) * (s.B:ℤ) := by
  obtain ⟨v,e,u,m⟩ := l
  obtain ⟨w,g,z,b⟩ := r
  have h : w - v < 12*(s.B:ℤ) := (Ten.island_span a m b).2
  rw [Ten.in_I] at e g
  cases j <;> simp only [Bool.false_eq_true,ite_false,ite_true] at e g ⊢ <;> omega

/-- The interval of aligned positions touched by an
island contains at most 14 bases directly and at most
20 when neighbor effects are included. -/
theorem aligned {s t : Size} {D A : Marks} (a : Island s t D A) {x : ℤ} {j : Bool}
    {i : ℕ} (l : touched s A j x) (r : touched s A j (x+i*s.B)) :
    i+1 ≤ if j then delta else 17 := by
  have h := diameter a l r
  rw [add_sub_cancel_left,← mul_assoc] at h
  have p : 0 < (s.B:ℤ) := by exact_mod_cast s.space
  have h' := lt_of_mul_lt_mul_right h p.le
  unfold delta
  cases j <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h' ⊢ <;> omega

end
end Gacs.Paper.Twelve
