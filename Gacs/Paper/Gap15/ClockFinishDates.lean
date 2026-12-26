module

public import Gacs.Paper.Gap15.ClockFinishJump

/-! G · §16.4 → §20.2. Observe a terminal pitch on the last completely old row and a zero pitch on the first of the permanently new rows in the interval. This selection also permits reverse motions. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}


namespace FinishSpan
variable {j : Stage p e} (fs : j.FinishSpan o a b k)

def latestCut (s : Level) (b : Time) := b+((splitSpan s+1:ℕ):Time)*s.high

theorem by_cut (s : Level) (b : Time) :
    b+(splitSpan s:Time)*s.high < latestCut s b ∧ latestCut s b + 900000000004*s.high ≤ splitEnd s b := by
  have pos : 0 < s.high := (limits s).2.2.1.trans_le (limits s).2.2.2.1
  refine ⟨add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr
    (Nat.lt_succ_self _)) pos) _,?_⟩
  rw [latestCut,splitEnd,add_assoc,←add_mul]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ zero_le
  exact_mod_cast (by omega : splitSpan s+1+900000000004 ≤ splitSpan s+1000000000008)

include fs

theorem first :
    ∃ u v, b ≤ u ∧ u < v ∧ v ≤ latestCut j.s b ∧
    (∀ i < j.s.Q, ¬youngAt j o u i) ∧ (∃ i < j.s.Q, youngAt j o v i) ∧
    ∃ i < j.s.Q, (stateRow j.r j.h o u i).age.val = j.s.U-1 := by
  let P (t : Time) := ∃ i < j.s.Q, youngAt j o t i
  obtain ⟨l,z⟩ := by_cut j.s b
  have hi : latestCut j.s b ≤ splitEnd j.s b := le_self_add.trans z
  have early : ¬P b := fun ⟨_,g,f⟩ => fs.start_old g f
  have on : 0 < j.s.Q := by have := (stages j.s).1; omega
  have late : P (latestCut j.s b) := ⟨0,on,fs.end_young l hi on⟩
  have stable : ∀ u v, b ≤ u → u ≤ v → v ≤ latestCut j.s b → ⌊u⌋₊ = ⌊v⌋₊ → P v → P u := by
    rintro u v _ _ _ e ⟨i,k,h⟩
    exact ⟨i,k,(young_grid e).mpr h⟩
  obtain ⟨u,v,bu,d,vt,p,wait⟩ := entry early late (le_self_add.trans l.le) stable
  have before (i : ℕ) (on : i < j.s.Q) : ¬youngAt j o u i :=
    fun h => wait u ⟨bu,d.1⟩ ⟨i,on,h⟩
  refine ⟨u,v,bu,d.1,vt,before,p,?_⟩
  obtain ⟨i,inside,new⟩ := p
  exact ⟨i,inside,(fs.cut inside bu d (vt.trans hi) (before i inside) new).1⟩

theorem last :
    ∃ v, b ≤ v ∧ v ≤ latestCut j.s b ∧
    (∀ t ∈ Set.Icc v (splitEnd j.s b), ∀ i < j.s.Q, youngAt j o t i) ∧
    ∃ i < j.s.Q, (stateRow j.r j.h o v i).age.val = 0 := by
  let P (t : Time) := ∀ w ∈ Set.Icc t (splitEnd j.s b), ∀ i < j.s.Q, youngAt j o w i
  obtain ⟨l,z⟩ := by_cut j.s b
  have hi : latestCut j.s b ≤ splitEnd j.s b := le_self_add.trans z
  have on : 0 < j.s.Q := by have := (stages j.s).1; omega
  have early : ¬P b := fun g => fs.start_old on (g b ⟨le_rfl,end_later ..⟩ 0 on)
  have late : P (latestCut j.s b) := fun _ h _ g => fs.end_young (l.trans_le h.1) h.2 g
  have stable : ∀ u v, b ≤ u → u ≤ v → v ≤ latestCut j.s b → ⌊u⌋₊ = ⌊v⌋₊ → P v → P u := by
    intro u v _ _ d e next w h i g
    rcases le_total v w with l|l
    · exact next w ⟨l,h.2⟩ i g
    have eq : ⌊w⌋₊ = ⌊v⌋₊ := le_antisymm (Nat.floor_mono l)
      (e.ge.trans (Nat.floor_mono h.1))
    exact (young_grid eq).mpr (next v ⟨le_rfl,d.trans hi⟩ i g)
  obtain ⟨u,v,bu,d,vt,p,wait⟩ := entry early late (le_self_add.trans l.le) stable
  refine ⟨v,bu.trans d.1.le,vt,p,?_⟩
  have no : ¬P u := wait u ⟨bu,d.1⟩
  unfold P at no
  push Not at no
  obtain ⟨w,hw,i,g,f⟩ := no
  have lt : w < v := lt_of_not_ge (fun z => f (p w ⟨z,hw.2⟩ i g))
  have old := mt (young_grid (j:=j) (o:=o) (n:=i) (d.2 w ⟨hw.1,lt⟩)).mpr f
  exact ⟨i,g,(fs.cut g bu d (vt.trans hi) old (p _ ⟨le_rfl,vt.trans hi⟩ i g)).2⟩

end FinishSpan


end Stage

end
end Gacs.Paper.Frontier
